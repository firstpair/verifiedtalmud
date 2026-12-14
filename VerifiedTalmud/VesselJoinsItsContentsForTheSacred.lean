import VerifiedTalmud.Catalog
/-! 23b:7–8. The first flag marks sacred food, the second that the items lie in one vessel. The verse calls the spoon full of incense one, so a vessel joins its contents for the sacred; for teruma it does not. The flags mark that one who immersed that day touched part of the contents and that the contents are joined. Fine flour, incense, frankincense and coals touched in part are disqualified in full. Rav Kahana and the abbreviated Rabbi Akiva are not modeled: the catalog cannot settle which Rav Kahana this is. -/
namespace Talmud.VesselJoinsItsContentsForTheSacred
open Catalog

def paragraph7 : List String := ["הכלי", "מצרף", "מה", "שבתוכו", "לקדש", "אבל", "לא", "לתרומה:", "מנה\"מ", "א\"ר", "חנין", "דאמר", "קרא", "(במדבר", "ז,", "יד)", "כף", "אחת", "עשרה", "זהב", "מלאה", "קטרת", "הכתוב", "עשאו", "לכל", "מה", "שבכף", "אחת"]
def paragraph8 : List String := ["מתיב", "רב", "כהנא", "הוסיף", "ר\"ע", "הסלת", "והקטרת", "והלבונה", "והגחלים", "שאם", "נגע", "טבול", "יום", "במקצתו", "פסל", "את", "כולו"]

def words : List String := paragraph7 ++ paragraph8
abbrev joined (forSacred sameVessel : Bool) := forSacred && sameVessel
abbrev allDisqualified (touchedPart joinedByVessel : Bool) := touchedPart && joinedByVessel

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 10).take 3 = ["חנין", "דאמר", "קרא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 0).take 5 = ["הכלי", "מצרף", "מה", "שבתוכו", "לקדש"]) ∧
    (joined true true = true ∧ joined false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 42).take 3 = ["פסל", "את", "כולו"]) ∧
    (allDisqualified true true = true ∧ allDisqualified false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VesselJoinsItsContentsForTheSacred
