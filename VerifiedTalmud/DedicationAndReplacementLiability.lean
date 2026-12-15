import VerifiedTalmud.Catalog
/-! 28b:11–14. Separate replacement value from the assessed benefit of offering a specific gift. Use a nonnegative surplus over benefit. Use the benefit branch for the right to choose the recipient. Allow the assessed benefits to differ between the two animals. -/
namespace Talmud.DedicationAndReplacementLiability
open Catalog

def paragraph11 : List String := ["וחכ\"א", "סתם", "חרמים", "לכהנים", "שנאמר", "(ויקרא", "כז,", "כא)", "כשדה", "החרם", "לכהן", "תהיה", "אחוזתו", "א\"כ", "למה", "נאמר", "כל", "חרם", "קדש", "קדשים", "הוא", "לה'", "שחל", "על", "קדשי", "קדשים", "ועל", "קדשים", "קלים"]
def paragraph12 : List String := ["מחרים", "אדם", "את", "קדשיו", "בין", "קדשי", "קדשים", "בין", "קדשים", "קלים", "אם", "נדר", "נותן", "דמיהן"]
def paragraph13 : List String := ["ואם", "נדבה", "נותן", "את", "טובתן", "שור", "זה", "עולה", "אומדין", "כמה", "אדם", "רוצה", "ליתן", "בשור", "זה", "להעלותו", "עולה", "אף", "על", "פי", "שאינו", "רשאי"]
def paragraph14 : List String := ["הבכור", "בין", "תם", "בין", "בעל", "מום", "מחרימין", "אותו", "וכיצד", "פודים", "אותו", "אומדין", "כמה", "אדם", "רוצה", "ליתן", "בבכור", "זה", "ליתנו", "לבן", "בתו", "או", "לבן", "אחותו:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev payment (vow : Bool) (value benefit : Nat) := if vow then value else benefit

theorem textualCase (b s : Nat) :
    ((words.drop 39).take 4 = ["אם", "נדר", "נותן", "דמיהן"] ∧
     (words.drop 43).take 5 = ["ואם", "נדבה", "נותן", "את", "טובתן"]) ∧
    (payment true (b+s) b > payment false (b+s) b ↔ 0 < s) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

theorem consequence (a b c d : Nat) :
    ((words.drop 65).take 8 = ["הבכור", "בין", "תם", "בין", "בעל", "מום", "מחרימין", "אותו"] ∧
     (words.drop 76).take 7 = ["אומדין", "כמה", "אדם", "רוצה", "ליתן", "בבכור", "זה"]) ∧
    (payment false a b = payment false c d ↔ b = d) := by
  refine ⟨by decide, ?_⟩
  simp [payment]

end Talmud.DedicationAndReplacementLiability
