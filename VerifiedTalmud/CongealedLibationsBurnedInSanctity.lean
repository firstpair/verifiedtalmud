import VerifiedTalmud.Catalog
/-! 11b:12–14. Rabbi Elazar bar Rabbi Tzadok’s baraita; the number counts years. The word “sanctity” links the congealed wine to leftover sacrifices. -/
namespace Talmud.CongealedLibationsBurnedInSanctity
open Catalog

def paragraph12 : List String := ["דתניא", "ר\"א", "בר", "רבי", "צדוק", "אומר", "לול", "קטן", "היה", "בין", "כבש", "למזבח", "במערבו", "של", "כבש", "אחת", "לשבעים", "שנה", "פרחי", "כהונה", "יורדין", "בו", "ומביאין", "יין", "קרוש", "שהוא", "דומה", "לעגולי", "דבילה", "ושורפין", "אותה", "בקדושה", "שנאמר", "(במדבר", "כח,", "ז)", "בקודש", "הסך", "נסך", "שכר", "לה'", "כשם", "שניסוכה", "בקדושה", "כך", "שריפתה", "בקדושה"]
def paragraph13 : List String := ["מאי", "משמע", "ואמר", "רבינא", "אתיא", "קודש", "קודש", "כתיב", "הכא", "בקודש", "וכתיב", "התם", "(שמות", "כט,", "לד)", "ושרפת", "את", "הנותר", "באש", "ולא", "יאכל", "כי", "קודש", "הם"]
def paragraph14 : List String := ["מה", "נותר", "שריפתו", "בקדושה", "אף", "האי", "נמי", "בקדושה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev cleaningDue (years : Nat) : Bool := 0 < years && years % 70 == 0
abbrev inSanctity (leftover congealedWine : Bool) : Bool := leftover || congealedWine

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 50).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 15).take 7 = ["אחת", "לשבעים", "שנה", "פרחי", "כהונה", "יורדין", "בו"]) ∧
    (cleaningDue 70 = true ∧ cleaningDue 35 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 71).take 8 = ["מה", "נותר", "שריפתו", "בקדושה", "אף", "האי", "נמי", "בקדושה"]) ∧
    (inSanctity false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CongealedLibationsBurnedInSanctity
