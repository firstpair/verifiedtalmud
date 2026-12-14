import VerifiedTalmud.Catalog
/-! 97b:14–15. The flags mark the reading that partial virginity suffices and a mature girl, whose signs of virginity are partly gone. Rabbi Meir reads “her virginity” as requiring all of it. For them “her virginity” includes even partial virginity, so a mature girl is permitted. Rabbi Shimon is taken as Rabbi Shimon ben Yoḥai; Rabbi Elazar is not linked because the name alone does not settle which Sage is meant. -/
namespace Talmud.PartialVirginityForTheHighPriest
open Catalog

def paragraph14 : List String := ["התם", "בקראי", "פליגי", "ר'", "מאיר", "סבר", "בתולה", "אפי'", "מקצת", "בתולים", "בתוליה", "עד", "דאיכא", "כולהו", "בתולים", "בבתוליה", "בכדרכה", "אין", "שלא", "כדרכה", "לא"]
def paragraph15 : List String := ["ר'", "אלעזר", "ור'", "שמעון", "סברי", "בתולה", "שלמה", "משמע", "בתוליה", "אפילו", "מקצת", "בתולים"]

def words : List String := paragraph14 ++ paragraph15
abbrev highPriestMay (partialSuffices matureGirl : Bool) := !matureGirl || partialSuffices

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["ר'", "מאיר"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 2 = ["ור'", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["עד", "דאיכא", "כולהו", "בתולים"]) ∧
    (highPriestMay false true = false ∧ highPriestMay p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 29).take 4 = ["בתוליה", "אפילו", "מקצת", "בתולים"]) ∧
    (highPriestMay true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PartialVirginityForTheHighPriest
