import VerifiedTalmud.Catalog
/-! 85a:9, 85a:27. Use effectiveness of potential betrothal and its prohibition as separate coordinates. Even a prohibited union may have legal effect, making its exclusion significant. Compare the two general clauses only. The continuation adds Rabbi Yehuda’s formulation and the free status wording of release. Test only the pairing of the initial permission formula with divorce and the freedom formula with manumission. Swapping these two fails for either recipient. -/
namespace Talmud.TheReachOfGeneralPermission
open Catalog

def paragraph9 : List String := ["גמ׳", "כללא", "דרישא", "לאתויי", "שאר", "חייבי", "כריתות", "כללא", "דסיפא", "לאתויי", "שאר", "חייבי", "לאוין", "(כגון", "עמוני", "ומואבי", "נתיני", "מצרי", "ואדומי)"]
def paragraph27 : List String := ["מתני׳", "גופו", "של", "גט", "הרי", "את", "מותרת", "לכל", "אדם"]
def context85bp1 : List String := ["רבי", "יהודה", "אומר", "ודן", "דיהוי", "ליכי", "מינאי", "ספר", "תירוכין", "ואגרת", "שבוקין", "וגט", "פטורין", "למהך", "להתנסבא", "לכל", "גבר", "דיתצביין", "גופו", "של", "גט", "שחרור", "הרי", "את", "בת", "חורין", "הרי", "את", "לעצמך:"]
def context85ap7 : List String := ["מתני׳", "הרי", "את", "מותרת", "לכל", "אדם", "אלא", "לאבא", "ולאביך", "לאחי", "ולאחיך", "לעבד", "ולעובד", "כוכבים", "ולכל", "מי", "שאין", "לה", "עליו", "קדושין", "כשר"]
def context85ap8 : List String := ["הרי", "את", "מותרת", "לכל", "אדם", "אלא", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין", "וכל", "מי", "שיש", "לה", "עליו", "קדושין", "אפילו", "בעבירה", "פסול:"]
def context85bp2 : List String := ["גמ׳", "פשיטא", "אמר", "לה", "לאשתו", "הרי", "את", "בת", "חורין", "לא", "אמר", "ולא", "כלום", "אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם", "לא", "אמר", "ולא", "כלום"]
def words : List String := paragraph9 ++ paragraph27

def removes (effective prohibited : Bool) := (effective, effective && prohibited)
def formula (wife permission : Bool) := wife == permission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context85bp1.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem twoGeneralizations (e p : Bool) :
    ((context85ap7.drop 14).take 7 = ["ולכל", "מי", "שאין", "לה", "עליו", "קדושין", "כשר"] ∧
     (context85ap8.drop 20).take 9 = ["וכל", "מי", "שיש", "לה", "עליו", "קדושין", "אפילו", "בעבירה", "פסול:"] ∧
     (words.drop 1).take 6 = ["כללא", "דרישא", "לאתויי", "שאר", "חייבי", "כריתות"] ∧
     (words.drop 7).take 6 = ["כללא", "דסיפא", "לאתויי", "שאר", "חייבי", "לאוין"]) ∧
    ((removes e true).1 = e ∧ (removes true p).1 = true ∧ removes true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem language (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (context85bp2.drop 13).take 8 = ["אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם"] ∧
     (words.drop 20).take 8 = ["גופו", "של", "גט", "הרי", "את", "מותרת", "לכל", "אדם"]) ∧
    (formula w w = true ∧ formula w (!w) = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheReachOfGeneralPermission
