import VerifiedTalmud.Catalog
/-! 44a:12–14, 44a:17–18, 44a:22–23. The list of eye conditions leads to a distinction in the text’s Temple service rules. With loss assumed, remaining roots place the case in the appearance category, also illustrated by the later tooth example. Model the specified difference from expected size in either direction, using a positive threshold. The adjoining account learns the ear term from a long-eared goat and supplies no corresponding numerical threshold for it. In Rav Ḥisda’s report from Ameimar a cut into the horn core differs from uprooting it. Ze’eiri places the red heifer example above the core. The intermediate case alone is unfit on this ground but insufficient for redemption. -/
namespace Talmud.ThreeWaysOfDrawingABoundary
open Catalog

def paragraph12 : List String := ["הצירן", "עיניו", "תרוטות", "וצירניות", "דומעות", "דולפות", "טורדות"]
def paragraph13 : List String := ["תנא", "הזדיר", "והלופין", "והתמיר", "זויר", "דמזור", "עיניה", "לופין", "דנפישין", "זיפיה", "תמיר", "שתמו", "זיפין", "והני", "גבי", "מומין", "תנו", "להו", "והתנן", "שנשרו", "ריסי", "עיניו", "פסול", "מפני", "מראית", "העין", "לא", "קשיא", "הא", "דאשתיור", "גרדומי", "הא", "דלא", "אישתיור", "גרדומי:"]
def paragraph14 : List String := ["מתני׳", "עיניו", "גדולות", "כשל", "עגל", "או", "קטנות", "כשל", "אווז", "גופו", "גדול", "מאבריו", "או", "קטן", "מאבריו", "חוטמו", "גדול", "מאבריו", "או", "קטן", "מאיבריו", "הצומם", "והצומע", "איזהו", "צומע", "כל", "שאזניו", "קטנות", "והצומם", "כל", "שאזניו", "דומות", "לספוג", "שפתו", "העליונה", "עודפת", "על", "התחתונה", "התחתונה", "עודפת", "על", "העליונה", "הרי", "זה", "מום", "ושנשרו", "שיניו", "פסול", "מפני", "מראית", "העין:"]
def paragraph17 : List String := ["חוטמו", "גדול", "כו':", "תנא", "כאצבע", "קטנה:"]
def paragraph18 : List String := ["הצימם", "והצימע:", "תנא", "אף", "הצימח", "לא", "הוו", "ידעי", "רבנן", "מאי", "צימח", "שמעו", "לההוא", "טייעא", "דהוה", "קאמר", "מאן", "דבעי", "צימח", "ואישתכח", "גדיא", "חזיזא"]
def paragraph22 : List String := ["מיתיבי", "נטלו", "קרניין", "וטלפיין", "וזכרותן", "עמהן", "פסולין", "ונפדין", "עליהן", "לא", "קשיא", "הא", "דאיתעקור", "איתעקורי", "הא", "דאיגום", "איגומי"]
def paragraph23 : List String := ["ודאיגום", "איגומי", "פסול", "ורמינהו", "פרה", "שקרניה", "וטלפיה", "שחורים", "יגוד", "תרגמה", "זעירי", "מעילוי", "זכרות:"]
def context44ap21 : List String := ["אמר", "רב", "חסדא", "אמר", "אמימר", "נטלו", "קרנותן", "וזכרותן", "עמהן", "פסולה", "ואין", "פודין", "עליהם", "נטלו", "טלפיים", "וזכרותם", "עמהן", "פסולין", "ונפדין", "עליהם"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph17 ++ paragraph18 ++ paragraph22 ++ paragraph23

inductive Horn where
  | aboveCore | cutCore | uprooted
  deriving DecidableEq
def fullCategory (lashLoss rootsRemain : Bool) := lashLoss && !rootsRemain
def beyond (expected observed unitSize : Nat) :=
  expected + unitSize ≤ observed ∨ observed + unitSize ≤ expected
def unfit (h : Horn) := decide (h ≠ .aboveCore)
def redeemable (h : Horn) := decide (h = .uprooted)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context44ap21.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «amemar» then decide ((context44ap21.drop 3).take 2 = ["אמר", "אמימר"]) else
  if p = «zeiri» then decide ((words.drop 148).take 1 = ["זעירי"]) else
  false

theorem roots (remaining : Bool) :
    ((words.drop 4).take 3 = ["דומעות", "דולפות", "טורדות"] ∧
     (words.drop 35).take 7 = ["הא", "דאשתיור", "גרדומי", "הא", "דלא", "אישתיור", "גרדומי:"] ∧
     (words.drop 87).take 6 = ["ושנשרו", "שיניו", "פסול", "מפני", "מראית", "העין:"]) ∧
    (fullCategory true remaining = false ↔ remaining = true) := by
  refine ⟨by decide, ?_⟩
  cases remaining <;> decide

theorem measure (x y u : Nat) :
    ((words.drop 96).take 3 = ["תנא", "כאצבע", "קטנה:"] ∧
     (words.drop 115).take 6 = ["מאן", "דבעי", "צימח", "ואישתכח", "גדיא", "חזיזא"]) ∧
    (0 < u → (beyond x y u ↔ u ≤ x - y ∨ u ≤ y - x)) := by
  refine ⟨by decide, ?_⟩
  unfold beyond
  omega

theorem horn (h : Horn) :
    (inPassage «rav-chisda» = true ∧
     inPassage «amemar» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 132).take 6 = ["הא", "דאיתעקור", "איתעקורי", "הא", "דאיגום", "איגומי"] ∧
     (words.drop 147).take 4 = ["תרגמה", "זעירי", "מעילוי", "זכרות:"]) ∧
    (unfit h = true ∧ redeemable h = false ↔ h = .cutCore) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreeWaysOfDrawingABoundary
