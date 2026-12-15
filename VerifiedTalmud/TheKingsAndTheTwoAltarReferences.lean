import VerifiedTalmud.Catalog
/-! 103b:10. Check that the supporting text follows the first king and precedes the next, keeping the royal names distinct. Split the narrative at the name Amon and count occurrences within each segment. -/
namespace Talmud.TheKingsAndTheTwoAltarReferences
open Catalog

def words : List String := ["[אחז", "בטל", "את", "העבודה]", "וחתם", "את", "התורה", "שנאמר", "(ישעיהו", "ח,", "טז)", "צור", "תעודה", "חתום", "תורה", "בלמודי", "מנשה", "קדר", "את", "האזכרות", "והרס", "את", "המזבח", "אמון", "[שרף", "את", "התורה]", "והעלה", "שממית", "על", "גבי", "המזבח", "אחז", "התיר", "את", "הערוה", "מנשה", "בא", "על", "אחותו"]

abbrev kings64 := [«ahaz»,«menasseh-(king-of-judah)»,«amon»]
abbrev position64 (x : String) := words.idxOf x

def inPassage (p : Person) : Bool :=
  if p = «ahaz» then decide ((words.drop 0).take 1 = ["[אחז"]) else
  if p = «isaiah» then decide ((words.drop 8).take 1 = ["(ישעיהו"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 16).take 1 = ["מנשה"]) else
  if p = «amon» then decide ((words.drop 23).take 1 = ["אמון"]) else
  false

theorem textualCase  :
    (inPassage «ahaz» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «amon» = true ∧
     (words.drop 4).take 3 = ["וחתם", "את", "התורה"] ∧
     (words.drop 11).take 5 = ["צור", "תעודה", "חתום", "תורה", "בלמודי"] ∧
     (words.drop 16).take 4 = ["מנשה", "קדר", "את", "האזכרות"]) ∧
    (kings64.Nodup ∧ position64 "[אחז" < position64 "(ישעיהו" ∧ position64 "(ישעיהו" < position64 "מנשה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ahaz» = true ∧
     inPassage «isaiah» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «amon» = true ∧
     (words.drop 20).take 3 = ["והרס", "את", "המזבח"] ∧
     (words.drop 23).take 9 = ["אמון", "[שרף", "את", "התורה]", "והעלה", "שממית", "על", "גבי", "המזבח"]) ∧
    ((words.take (position64 "אמון")).count "המזבח" = 1 ∧ (words.drop (position64 "אמון")).count "המזבח" = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheKingsAndTheTwoAltarReferences
