import VerifiedTalmud.Catalog
/-! 38a:5–7. Assume ordinary communication and a protest outside the possessor’s presence. Vary the legal status of such a protest. Represent the emergency as disrupting interprovincial communication only. The question about choosing these provinces continues. -/
namespace Talmud.ProtestAcrossProvincesInAnEmergency
open Catalog

def paragraph5 : List String := ["גמ׳", "מאי", "קסבר", "ת\"ק", "אי", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "אפילו", "יהודה", "וגליל", "נמי", "אי", "קסבר", "מחאה", "שלא", "בפניו", "לא", "הויא", "מחאה", "אפילו", "יהודה", "ויהודה", "נמי", "לא"]
def paragraph6 : List String := ["א\"ר", "אבא", "בר", "ממל", "אמר", "רב", "לעולם", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "ומשנתינו", "בשעת", "חירום", "שנו", "ומ\"ש", "יהודה", "וגליל", "דנקיט"]
def paragraph7 : List String := ["הא", "קא", "משמע", "לן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev effective (remoteAllowed sameProvince emergency : Bool) := remoteAllowed && (sameProvince || !emergency)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 28).take 4 = ["א\"ר", "אבא", "בר", "ממל"]) else
  if p = «rav» then decide ((words.drop 33).take 1 = ["רב"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 11 = ["אי", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "אפילו", "יהודה", "וגליל", "נמי"] ∧
     (words.drop 23).take 5 = ["אפילו", "יהודה", "ויהודה", "נמי", "לא"]) ∧
    (effective r true false = effective r false false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 17 = ["א\"ר", "אבא", "בר", "ממל", "אמר", "רב", "לעולם", "קסבר", "מחאה", "שלא", "בפניו", "הויא", "מחאה", "ומשנתינו", "בשעת", "חירום", "שנו"] ∧
     (words.drop 45).take 4 = ["ומ\"ש", "יהודה", "וגליל", "דנקיט"]) ∧
    (effective true true h ≠ effective true false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ProtestAcrossProvincesInAnEmergency
