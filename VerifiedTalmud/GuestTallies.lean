import VerifiedTalmud.Catalog
/-! 58a:5. Count one for each of meat, wine and fine loaves. Each item is explicitly one. The total matches the three kinds in the first list. -/
namespace Talmud.GuestTallies
open Catalog

def words : List String := ["הוא", "היה", "אומר", "אורח", "טוב", "מהו", "אומר", "כמה", "טרחות", "טרח", "בעל", "הבית", "בשבילי", "כמה", "בשר", "הביא", "לפני", "כמה", "יין", "הביא", "לפני", "כמה", "גלוסקאות", "הביא", "לפני", "וכל", "מה", "שטרח", "לא", "טרח", "אלא", "בשבילי", "אבל", "אורח", "רע", "מהו", "אומר", "מה", "טורח", "טרח", "בעל", "הבית", "זה", "פת", "אחת", "אכלתי", "חתיכה", "אחת", "אכלתי", "כוס", "אחד", "שתיתי", "כל", "טורח", "שטרח", "בעל", "הבית", "זה", "לא", "טרח", "אלא", "בשביל", "אשתו", "ובניו"]

theorem textualCase (a b c : Nat) :
    ((words.drop 13).take 12 = ["כמה", "בשר", "הביא", "לפני", "כמה", "יין", "הביא", "לפני", "כמה", "גלוסקאות", "הביא", "לפני"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c : Nat) :
    ((words.drop 43).take 9 = ["פת", "אחת", "אכלתי", "חתיכה", "אחת", "אכלתי", "כוס", "אחד", "שתיתי"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3 ∧ a = b ∧ b = c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GuestTallies
