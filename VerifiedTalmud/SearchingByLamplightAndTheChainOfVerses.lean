import VerifiedTalmud.Catalog
/-! 8a:1. The wording denies a proof and then introduces a reminder before any of the four references. Locate the search in Genesis and the search by lamps in Zephaniah before the Proverbs citation. -/
namespace Talmud.SearchingByLamplightAndTheChainOfVerses
open Catalog

def words : List String := ["מפני", "שאור", "הנר", "יפה", "לבדיקה", "ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "(שמות", "יב,", "יט)", "שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם", "ואומר", "(בראשית", "מד,", "יב)", "ויחפש", "בגדול", "החל", "ואומר", "(צפניה", "א,", "יב)", "בעת", "ההיא", "אחפש", "את", "ירושלים", "בנרות", "ואומר", "(משלי", "כ,", "כז)", "נר", "ה'", "נשמת", "אדם", "חופש", "כל", "חדרי", "בטן"]

abbrev precedes62 (a b : String) := words.idxOf a < words.idxOf b
abbrev sequence62 := ["(שמות","(בראשית","(צפניה","(משלי"]

def inPassage (p : Person) : Bool :=
  if p = «zephaniah» then decide ((words.drop 29).take 1 = ["(צפניה"]) else
  false

theorem textualCase  :
    (inPassage «zephaniah» = true ∧
     (words.drop 5).take 6 = ["ואע\"פ", "שאין", "ראיה", "לדבר", "זכר", "לדבר"] ∧
     (words.drop 15).take 6 = ["שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם"]) ∧
    (precedes62 "ראיה" "זכר" ∧ precedes62 "זכר" "(שמות" ∧ sequence62.all (fun x => words.contains x) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zephaniah» = true ∧
     (words.drop 25).take 3 = ["ויחפש", "בגדול", "החל"] ∧
     (words.drop 32).take 6 = ["בעת", "ההיא", "אחפש", "את", "ירושלים", "בנרות"]) ∧
    (precedes62 "ויחפש" "(צפניה" ∧ precedes62 "(צפניה" "אחפש" ∧ precedes62 "אחפש" "בנרות" ∧ precedes62 "בנרות" "(משלי" ∧ words.idxOf "(משלי" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SearchingByLamplightAndTheChainOfVerses
