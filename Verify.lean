module

import Positive_Trees
import all Positive_Trees.ArrayRank
import all Positive_Trees.Average
import all Positive_Trees.BadFormula
import all Positive_Trees.Basic
import all Positive_Trees.Canonical
import all Positive_Trees.Classification
import all Positive_Trees.Clopens
import all Positive_Trees.Comb
import all Positive_Trees.Comparison
import all Positive_Trees.Content
import all Positive_Trees.Definable
import all Positive_Trees.Deletion
import all Positive_Trees.Density
import all Positive_Trees.DensityBlocks
import all Positive_Trees.DensityBridge
import all Positive_Trees.DensityCode
import all Positive_Trees.DensityCore
import all Positive_Trees.DensityDecode
import all Positive_Trees.DensityPerfect
import all Positive_Trees.DensitySelect
import all Positive_Trees.DerivativeTest
import all Positive_Trees.Diagonal
import all Positive_Trees.EffectiveComb
import all Positive_Trees.EffectiveFlow
import all Positive_Trees.EffectivePadding
import all Positive_Trees.EffectivePath
import all Positive_Trees.EffectiveTests
import all Positive_Trees.Enumeration
import all Positive_Trees.Extraction
import all Positive_Trees.Flow
import all Positive_Trees.FlowCode
import all Positive_Trees.FlowDefs
import all Positive_Trees.Forcing
import all Positive_Trees.FrameBridge
import all Positive_Trees.Hit
import all Positive_Trees.HitEnumeration
import all Positive_Trees.Ideal
import all Positive_Trees.Model
import all Positive_Trees.OpenProgram
import all Positive_Trees.Oracles
import all Positive_Trees.Packet
import all Positive_Trees.Padding
import all Positive_Trees.Paths
import all Positive_Trees.Principles
import all Positive_Trees.Queries
import all Positive_Trees.Rank
import all Positive_Trees.Relative
import all Positive_Trees.Requests
import all Positive_Trees.Small
import all Positive_Trees.TestFormula
import all Positive_Trees.Threshold
import all Positive_Trees.Translations
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let expected := #[
    `Positive_Trees.ArrayRank,
    `Positive_Trees.Average,
    `Positive_Trees.BadFormula,
    `Positive_Trees.Basic,
    `Positive_Trees.Canonical,
    `Positive_Trees.Classification,
    `Positive_Trees.Clopens,
    `Positive_Trees.Comb,
    `Positive_Trees.Comparison,
    `Positive_Trees.Content,
    `Positive_Trees.Definable,
    `Positive_Trees.Deletion,
    `Positive_Trees.Density,
    `Positive_Trees.DensityBlocks,
    `Positive_Trees.DensityBridge,
    `Positive_Trees.DensityCode,
    `Positive_Trees.DensityCore,
    `Positive_Trees.DensityDecode,
    `Positive_Trees.DensityPerfect,
    `Positive_Trees.DensitySelect,
    `Positive_Trees.DerivativeTest,
    `Positive_Trees.Diagonal,
    `Positive_Trees.EffectiveComb,
    `Positive_Trees.EffectiveFlow,
    `Positive_Trees.EffectivePadding,
    `Positive_Trees.EffectivePath,
    `Positive_Trees.EffectiveTests,
    `Positive_Trees.Enumeration,
    `Positive_Trees.Extraction,
    `Positive_Trees.Flow,
    `Positive_Trees.FlowCode,
    `Positive_Trees.FlowDefs,
    `Positive_Trees.Forcing,
    `Positive_Trees.FrameBridge,
    `Positive_Trees.Hit,
    `Positive_Trees.HitEnumeration,
    `Positive_Trees.Ideal,
    `Positive_Trees.Model,
    `Positive_Trees.OpenProgram,
    `Positive_Trees.Oracles,
    `Positive_Trees.Packet,
    `Positive_Trees.Padding,
    `Positive_Trees.Paths,
    `Positive_Trees.Principles,
    `Positive_Trees.Queries,
    `Positive_Trees.Rank,
    `Positive_Trees.Relative,
    `Positive_Trees.Requests,
    `Positive_Trees.Small,
    `Positive_Trees.TestFormula,
    `Positive_Trees.Threshold,
    `Positive_Trees.Translations]
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let origin := env.header.moduleNames[index.toNat]!
    unless (`Positive_Trees).isPrefixOf origin do continue
    found := found.insert origin
    count := count + 1
    for ax in ← collectAxioms name do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} used by {name} in {origin}"
      used := used.insert ax
  for m in expected do
    unless found.contains m do throwError "Missing or empty module: {m}"
  if count == 0 then throwError "Empty audit"
  logInfo m!"Checked {count} declarations in {found.toList.length} modules; axioms: {used.toList}"

#check Positive_Trees.Packet.separation
#check Positive_Trees.Packet.separation_of_nonforcing
#check Positive_Trees.Domain.ideal_classification
#check Positive_Trees.Density.Family.simultaneous

#print axioms Positive_Trees.PPlain.minus
#print axioms Positive_Trees.Small.avoid
#print axioms Positive_Trees.Packet.initial
#print axioms Positive_Trees.Hit.test_count
#print axioms Positive_Trees.Hit.r_iff
#print axioms Positive_Trees.Packet.rank_ce
#print axioms Positive_Trees.Packet.array_rank
#print axioms Positive_Trees.Forcing.Frame.truth
#print axioms Positive_Trees.Packet.Program.bad_definable
#print axioms Positive_Trees.Packet.extension_of_nonforcing
#print axioms Positive_Trees.Packet.separation
#print axioms Positive_Trees.Packet.separation_of_nonforcing
#print axioms Positive_Trees.Comb.unique_accumulation
#print axioms Positive_Trees.Comb.tree_computes
#print axioms Positive_Trees.Comb.effectively_proper
#print axioms Positive_Trees.Translations.master
#print axioms Positive_Trees.Density.Family.simultaneous
#print axioms Positive_Trees.Content.bound_iff_partial
#print axioms Positive_Trees.Flow.positive_perfect
#print axioms Positive_Trees.Domain.ideal_classification
#print axioms Positive_Trees.Domain.ideal_comparison
