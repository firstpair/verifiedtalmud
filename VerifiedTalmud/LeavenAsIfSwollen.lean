import VerifiedTalmud.Catalog
/-! 2:3:2. The second chain runs from Rebbi Simeon ben Laqish to Rebbi Jonah, not the other way. The first teller, Rebbi Yose, is not named: the catalog has no entry for this Amora. Volume is counted in half eggs; the House of Hillel require 2. Treating the souring agent as if swollen lets 1 suffice for the House of Shammai. -/
namespace Talmud.LeavenAsIfSwollen
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "חִילְפַיי", "רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "כְּתָפוּחַ", "עוֹשִׂין", "אוֹתוֹ", "בֵּית", "שַׁמַּי."]

abbrev transmits (teller source : Person) : Bool := teller == «rabbi-yonah» && source == «rabbi-shimon-b-lakish»
abbrev impure (asIfSwollen : Bool) (halfEggs : Nat) : Bool := asIfSwollen || decide (2 ≤ halfEggs)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hilfai» then decide ((words.drop 3).take 3 = ["בְשֵׁם", "רִבִּי", "חִילְפַיי"]) else
  if p = «rabbi-yonah» then decide ((words.drop 6).take 3 = ["רִבִּי", "יוֹנָה", "בְשֵׁם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hilfai» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 7 = ["רִבִּי", "יוֹנָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) ∧
    (transmits «rabbi-yonah» «rabbi-shimon-b-lakish» = true ∧ transmits «rabbi-shimon-b-lakish» «rabbi-yonah» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-hilfai» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 5 = ["כְּתָפוּחַ", "עוֹשִׂין", "אוֹתוֹ", "בֵּית", "שַׁמַּי."]) ∧
    (impure true 1 = true ∧ impure false 1 = false ∧ impure false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenAsIfSwollen
