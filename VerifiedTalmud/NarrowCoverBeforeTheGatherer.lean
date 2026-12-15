import VerifiedTalmud.Catalog
/-! 9b:5. The flags mark the One who gathers the sea and an idol in the Temple. The “cover” (masekha) is read as a molten idol that became a rival to the One who gathers the waters of the sea; Rabbi Yonatan here is the Amora cited by Rabbi Shmuel bar Naḥmani. The flags mark reaching the verse and understanding it of the idol. When he reached the verse and saw that for the One who gathers the sea a molten idol became a rival, he wept. -/
namespace Talmud.NarrowCoverBeforeTheGatherer
open Catalog

def words : List String := ["(ישעיהו", "כח,", "כ)", "והמסכה", "צרה", "כהתכנס", "א\"ר", "שמואל", "בר", "נחמני", "כי", "מטי", "רבי", "יונתן", "להאי", "קרא", "בכי", "אמר", "מאן", "דכתיב", "ביה", "(תהלים", "לג,", "ז)", "כונס", "כנד", "מי", "הים", "נעשית", "לו", "מסכה", "צרה"]

abbrev rivalFor (gathersSea idolInTemple : Bool) : Bool := gathersSea && idolInTemple
abbrev wept (readVerse understoodIdol : Bool) : Bool := readVerse && understoodIdol

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 7).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 12).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 3).take 3 = ["והמסכה", "צרה", "כהתכנס"]) ∧
    (rivalFor true true = true ∧ rivalFor g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 24).take 8 = ["כונס", "כנד", "מי", "הים", "נעשית", "לו", "מסכה", "צרה"]) ∧
    (wept true true = true ∧ wept false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.NarrowCoverBeforeTheGatherer
