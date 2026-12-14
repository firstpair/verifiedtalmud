import VerifiedTalmud.Catalog
/-! 130a:16–17. The flags mark tefillin in his hand and their turning into dove’s wings. He was holding tefillin, but when he opened his hand dove’s wings were found, so he was not caught. Israel is likened to a dove: as its wings protect the dove, the mitzvot protect Israel. Protection follows when both hold. -/
namespace Talmud.ElishaManOfWings
open Catalog

def paragraph16 : List String := ["ואמאי", "קרו", "ליה", "אלישע", "בעל", "כנפים", "שפעם", "אחת", "גזרה", "מלכות", "הרשעה", "גזרה", "על", "ישראל", "שכל", "המניח", "תפילין", "על", "ראשו", "יקרו", "את", "מוחו", "והיה", "אלישע", "מניח", "תפילין", "ויצא", "לשוק", "וראהו", "קסדור", "אחד", "רץ", "מלפניו", "ורץ", "אחריו", "כיון", "שהגיע", "אצלו", "נטלן", "מראשו", "ואחזן", "בידו", "א\"ל", "מה", "בידך", "אמר", "לו", "כנפי", "יונה", "פשט", "את", "ידו", "ונמצאו", "בה", "כנפי", "יונה", "לפיכך", "היו", "קוראין", "אותו", "בעל", "כנפים"]
def paragraph17 : List String := ["מאי", "שנא", "כנפי", "יונה", "דא\"ל", "ולא", "א\"ל", "שאר", "עופות", "משום", "דדמיא", "כנסת", "ישראל", "ליונה", "שנאמר", "(תהלים", "סח,", "יד)", "כנפי", "יונה", "נחפה", "בכסף", "ואברותיה", "בירקרק", "חרוץ", "מה", "יונה", "זו", "כנפיה", "מגינות", "עליה", "אף", "ישראל", "מצות", "מגינות", "עליהן:"]

def words : List String := paragraph16 ++ paragraph17
abbrev caught (heldTefillin turnedToWings : Bool) : Bool := heldTefillin && !turnedToWings
abbrev shielded (likeDove keepsMitzvot : Bool) : Bool := likeDove && keepsMitzvot

def inPassage (p : Person) : Bool :=
  if p = «elisha-the-master-of-the-wings» then decide ((words.drop 3).take 1 = ["אלישע"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «elisha-the-master-of-the-wings» = true ∧
     (words.drop 52).take 4 = ["ונמצאו", "בה", "כנפי", "יונה"]) ∧
    (caught h true = false ∧ caught true false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (k : Bool) :
    (inPassage «elisha-the-master-of-the-wings» = true ∧
     (words.drop 93).take 4 = ["אף", "ישראל", "מצות", "מגינות"]) ∧
    (shielded true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ElishaManOfWings
