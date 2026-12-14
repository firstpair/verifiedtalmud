import VerifiedTalmud.Catalog
/-! 91b:8. Take the plural as at least two stones and the singular as one. This is the difficulty Rabbi Yitzḥak addresses. The appended teaching resolves the two wordings by a merger. -/
namespace Talmud.StonesBecomeOne
open Catalog

def words : List String := ["כתיב", "(בראשית", "כח,", "יא)", "ויקח", "מאבני", "המקום", "וכתיב", "ויקח", "את", "האבן", "אמר", "רבי", "יצחק", "מלמד", "שנתקבצו", "כל", "אותן", "אבנים", "למקום", "אחד", "וכל", "אחת", "ואחת", "אומרת", "עלי", "יניח", "צדיק", "זה", "ראשו", "תנא", "וכולן", "נבלעו", "באחד"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 13).take 1 = ["יצחק"]) else
  false

theorem textualCase (p s : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 4).take 3 = ["ויקח", "מאבני", "המקום"] ∧
     (words.drop 8).take 3 = ["ויקח", "את", "האבן"]) ∧
    (p ≥ 2 → s = 1 → p ≠ s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p s : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 31).take 3 = ["וכולן", "נבלעו", "באחד"]) ∧
    (p ≥ 2 → s = 1 → 1 ≤ p - s ∧ s ≤ p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StonesBecomeOne
