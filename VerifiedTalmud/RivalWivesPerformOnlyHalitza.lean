import VerifiedTalmud.Catalog
/-! 13b:13–14. The first flag marks Beit Shammai’s view, the second ḥalitza rather than levirate marriage. Beit Shammai disqualify after ḥalitza and validate after levirate marriage; Beit Hillel the reverse. The schools are not catalog persons. The flags mark ḥalitza and levirate marriage. He proposed that rival wives perform ḥalitza and not enter levirate marriage; the mishna’s statement that Beit Hillel validate excludes his view. -/
namespace Talmud.RivalWivesPerformOnlyHalitza
open Catalog

def paragraph13 : List String := ["חלצו", "בית", "שמאי", "פוסלים", "וכו':", "פשיטא"]
def paragraph14 : List String := ["לאפוקי", "דרבי", "יוחנן", "בן", "נורי", "דאמר", "בואו", "ונתקן", "להם", "לצרות", "שיהו", "חולצות", "ולא", "מתייבמות", "קמ\"ל", "דבית", "הלל", "מכשירים:"]

def words : List String := paragraph13 ++ paragraph14
abbrev disqualifiedFromPriesthood (shammaiView halitzaDone : Bool) := shammaiView == halitzaDone
abbrev ybnEnactment (halitza levirate : Bool) := halitza && !levirate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 7).take 4 = ["דרבי", "יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 0).take 4 = ["חלצו", "בית", "שמאי", "פוסלים"]) ∧
    (disqualifiedFromPriesthood true true = true ∧ disqualifiedFromPriesthood false true = false ∧ disqualifiedFromPriesthood true false = false ∧ disqualifiedFromPriesthood s s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 12).take 8 = ["בואו", "ונתקן", "להם", "לצרות", "שיהו", "חולצות", "ולא", "מתייבמות"]) ∧
    (ybnEnactment true false = true ∧ ybnEnactment true true = false ∧ ybnEnactment false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RivalWivesPerformOnlyHalitza
