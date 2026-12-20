import VerifiedTalmud.Catalog
/-! 41a:1, 41a:14. Measure the two distances down from a common origin, following Rabbi Ḥanina ben Antigonos’s identification of the upper joint. The difference arises for a tail reaching the upper marker but falling short of the lower one. The question refers back to the disqualifications from sacrifice. In the following derivation worship, designation for worship and goring are independent of the first category. These exclusions alone do not license ordinary slaughter. -/
namespace Talmud.TheCalfsTailAndFurtherExclusions
open Catalog

def paragraph1 : List String := ["גמ׳", "תנא", "קפץ", "העליון", "ולא", "קפץ", "התחתון", "וכנגדו", "בגמל", "ניכר:"]
def paragraph14 : List String := ["ושנעבדה", "בו", "עבירה", "וכו':", "מנא", "הני", "מילי"]
def context40bp18 : List String := ["מתני׳", "זנב", "העגל", "שאינה", "מגעת", "לערקוב", "אמרו", "חכמים", "כל", "מרבית", "עגלים", "כן", "כל", "זמן", "שיהו", "מגדלין", "הן", "נמתחות", "איזהו", "ערקוב", "שאמרו", "ר'", "חנינא", "בן", "אנטיגנוס", "אומר", "בערקוב", "שבאמצע", "הירך:"]
def context41ap5 : List String := ["מתני׳", "ואלו", "שאין", "שוחטין", "עליהן", "לא", "במקדש", "ולא", "במדינה", "חוורור", "והמים", "שאין", "קבועין", "וחוטין", "הפנימיות", "שנפגמו", "אבל", "לא", "שנעקרו", "ובעל", "גרב", "ובעל", "יבלת", "ובעל", "חזזית", "זקן", "וחולה", "ומזוהם", "ושנעבדה", "בו", "עבירה", "ושהמית", "אדם", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "הבעלים"]
def context41ap15 : List String := ["דת\"ר", "(ויקרא", "א,", "ב)", "מן", "הבהמה", "להוציא", "רובע", "ונרבע", "מן", "הבקר", "להוציא", "את", "הנעבד", "מן", "הצאן", "להוציא", "את", "המוקצה", "ומן", "הצאן", "להוציא", "את", "הנוגח"]
def words : List String := paragraph1 ++ paragraph14

def reaches (joint length : Nat) := joint ≤ length
def excluded (offense worship designated gored : Bool) := offense || worship || designated || gored

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-antigonos» then decide ((context40bp18.drop 22).take 3 = ["חנינא", "בן", "אנטיגנוס"]) else
  false

theorem joint (upper lower length : Nat) :
    (inPassage «rabbi-hanina-b-antigonos» = true ∧
     (words.drop 2).take 8 = ["קפץ", "העליון", "ולא", "קפץ", "התחתון", "וכנגדו", "בגמל", "ניכר:"]) ∧
    ((reaches upper length ∧ ¬reaches lower length) ↔ upper ≤ length ∧ length < lower) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem animals (used setAside gored : Bool) :
    ((context41ap5.drop 28).take 3 = ["ושנעבדה", "בו", "עבירה"] ∧
     (context41ap15.drop 9).take 15 = ["מן", "הבקר", "להוציא", "את", "הנעבד", "מן", "הצאן", "להוציא", "את", "המוקצה", "ומן", "הצאן", "להוציא", "את", "הנוגח"] ∧
     (words.drop 10).take 7 = ["ושנעבדה", "בו", "עבירה", "וכו':", "מנא", "הני", "מילי"]) ∧
    (excluded false used setAside gored = false ↔ used = false ∧ setAside = false ∧ gored = false) := by
  refine ⟨by decide, ?_⟩
  cases used <;> cases setAside <;> cases gored <;> decide

end Talmud.TheCalfsTailAndFurtherExclusions
