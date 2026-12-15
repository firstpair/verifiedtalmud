import VerifiedTalmud.Catalog
/-! 43a:1–3. Treat the comparison to land as a legal classification. A document is movable but lacks intrinsic monetary value under this derivation. The neighbor clause excludes consecrated goods. Compare the scope of the oath and payment rules, without equating their consequences. -/
namespace Talmud.TheTwoBaileesAndTheFourExclusions
open Catalog

def paragraph1 : List String := ["(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כלל", "כסף", "או", "כלים", "פרט", "לשמור", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "דבר", "המטלטל", "וגופו", "ממון", "אף", "כל", "דבר", "המטלטל", "וגופו", "ממון"]
def paragraph2 : List String := ["יצאו", "קרקעות", "שאין", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "שאף", "על", "פי", "שמטלטלין", "אין", "גופן", "ממון", "הקדש", "רעהו", "כתיב"]
def paragraph3 : List String := ["נושא", "שכר", "אינו", "משלם", "מנלן", "דתנו", "רבנן", "(שמות", "כב,", "ו)", "כי", "יתן", "איש", "אל", "רעהו", "כלל", "חמור", "או", "שור", "או", "שה", "פרט", "וכל", "בהמה", "לשמור", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "כו'", "עד", "הקדש", "רעהו", "כתיב:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Asset where | goods | land | bondservant | document | sacred deriving DecidableEq
open Asset
abbrev movable (a : Asset) := a ≠ land ∧ a ≠ bondservant
abbrev included (a : Asset) := movable a ∧ a ≠ document ∧ a ≠ sacred

theorem textualCase  :
    ((words.drop 28).take 4 = ["דבר", "המטלטל", "וגופו", "ממון"] ∧
     (words.drop 38).take 8 = ["יצאו", "קרקעות", "שאין", "מטלטלין", "יצאו", "עבדים", "שהוקשו", "לקרקעות"] ∧
     (words.drop 46).take 9 = ["יצאו", "שטרות", "שאף", "על", "פי", "שמטלטלין", "אין", "גופן", "ממון"]) ∧
    (movable document ∧ ¬ included document ∧ ¬ movable bondservant) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Asset) :
    ((words.drop 55).take 3 = ["הקדש", "רעהו", "כתיב"] ∧
     (words.drop 58).take 5 = ["נושא", "שכר", "אינו", "משלם", "מנלן"] ∧
     (words.drop 89).take 4 = ["עד", "הקדש", "רעהו", "כתיב:"]) ∧
    (included a ↔ a = goods) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoBaileesAndTheFourExclusions
