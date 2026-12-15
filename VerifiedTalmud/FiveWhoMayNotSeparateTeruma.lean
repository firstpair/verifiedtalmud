import VerifiedTalmud.Catalog
/-! 153b:1–2. Five categories: a deaf-mute, an imbecile, a minor, one who separates what is not his, and a gentile for a Jew. category 1 to 5 numbers them, 0 an ordinary owner. His status is uncertain. The first flag is that the separator is a deaf-mute; the second that he owns the produce. -/
namespace Talmud.FiveWhoMayNotSeparateTeruma
open Catalog

def paragraph1 : List String := ["לא", "תצא", "לחולין", "מפני", "שהוא", "ספק"]
def paragraph2 : List String := ["כי", "תיבעי", "לך", "אליבא", "דרבנן", "דתנן", "חמשה", "לא", "יתרומו", "ואם", "תרמו", "אין", "תרומתן", "תרומה", "אלו", "הן", "חרש", "שוטה", "וקטן", "והתורם", "את", "שאינו", "שלו", "ונכרי", "שתרם", "את", "של", "ישראל", "אפילו", "ברשותו", "אין", "תרומתו", "תרומה"]

def words : List String := paragraph1 ++ paragraph2
abbrev validTeruma (category : Nat) : Bool := decide (category = 0)
abbrev listed (deafMute owner : Bool) : Bool := deafMute || !owner

theorem textualCase  :
    ((words.drop 12).take 8 = ["חמשה", "לא", "יתרומו", "ואם", "תרמו", "אין", "תרומתן", "תרומה"]) ∧
    (validTeruma 0 = true ∧ (List.range 5).all (fun i => !validTeruma (i + 1)) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 0).take 6 = ["לא", "תצא", "לחולין", "מפני", "שהוא", "ספק"]) ∧
    (listed true o = true ∧ listed false true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FiveWhoMayNotSeparateTeruma
