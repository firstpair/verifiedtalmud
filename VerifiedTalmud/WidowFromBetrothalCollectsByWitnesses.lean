import VerifiedTalmud.Catalog
/-! 17b:5–7. If she collects only by witnesses to the husband’s death, the heir could claim he paid, and the Sages’ enactment would be useless. The model marks where the heir could make that claim: a place where no contract is written, or no contract in hand. Mar Kashisha son of Rav Ḥisda asked Rav Ashi; anyone the model marks as the questioner is he. -/
namespace Talmud.WidowFromBetrothalCollectsByWitnesses
open Catalog

def paragraph5 : List String := ["הדר", "אמר", "אביי", "לאו", "מלתא", "היא", "דאמרי", "דאי", "סלקא", "דעתך", "במקום", "שאין", "כותבין", "כתובה", "עסקינן", "אבל", "במקום", "שכותבין", "כתובה", "אי", "נקיטא", "כתובה", "גביא", "אי", "לא", "לא", "גביא", "אלמנה", "מן", "האירוסין", "במאי", "גביא"]
def paragraph6 : List String := ["בעדי", "מיתת", "בעל", "לטעון", "ולימא", "פרעתיה", "וכי", "תימא", "הכי", "נמי", "אם", "כן", "מה", "הועילו", "חכמים", "בתקנתן"]
def paragraph7 : List String := ["א\"ל", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי", "ואלמנה", "מן", "האירוסין", "דאית", "לה", "כתובה", "מנא", "לן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev heirClaimsPaid (writtenPlace hasContract : Bool) : Bool := !writtenPlace || !hasContract
abbrev challenged (p : Person) : Bool := decide (p = «mar-keshisha-son-of-rav-hisda»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «mar-keshisha-son-of-rav-hisda» then decide ((words.drop 49).take 5 = ["מר", "קשישא", "בריה", "דרב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 54).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 42).take 6 = ["אם", "כן", "מה", "הועילו", "חכמים", "בתקנתן"]) ∧
    (heirClaimsPaid false c = true ∧ heirClaimsPaid true true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «mar-keshisha-son-of-rav-hisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 48).take 8 = ["א\"ל", "מר", "קשישא", "בריה", "דרב", "חסדא", "לרב", "אשי"]) ∧
    (∀ p : Person, challenged p = true → p = «mar-keshisha-son-of-rav-hisda») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.WidowFromBetrothalCollectsByWitnesses
