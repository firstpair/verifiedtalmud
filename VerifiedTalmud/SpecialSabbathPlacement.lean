import VerifiedTalmud.Catalog
/-! 30a:24–25. Number the days of the week ending with that Sabbath from one to seven and let d be the day of the New Moon. Let p be the day of Purim and s the next Sabbath strictly after it, counted on one calendar. -/
namespace Talmud.SpecialSabbathPlacement
open Catalog

def paragraph24 : List String := ["ברביעית", "(שמות", "יב,", "ב)", "החדש", "הזה", "לכם:", "תנו", "רבנן", "ר\"ח", "אדר", "שחל", "להיות", "בשבת", "קורין", "כי", "תשא", "ומפטירין", "ביהוידע", "ואי", "זו", "היא", "שבת", "ראשונה", "כל", "שחל", "ר\"ח", "אדר", "להיות", "בתוכה", "ואפילו", "בערב", "שבת", "בשניה", "זכור", "ומפטירין", "(שמואל", "א", "טו,", "ב)", "פקדתי", "ואי", "זו", "היא", "שבת", "שניה", "כל", "שחל", "פורים", "להיות", "בתוכה", "ואפילו", "בערב", "שבת"]
def paragraph25 : List String := ["בשלישית", "פרה", "אדומה", "ומפטירין", "(יחזקאל", "לו,", "כה)", "וזרקתי", "עליכם", "ואי", "זו", "היא", "שבת", "שלישית", "כל", "שסמוכה", "לפורים", "מאחריה", "ברביעית", "החדש", "הזה", "ומפטירין", "(יחזקאל", "מה,", "ט)", "כה", "אמר", "ה'", "[אלהים]", "בראשון", "באחד", "לחדש"]

def words : List String := paragraph24 ++ paragraph25


theorem textualCase (d : Nat) :
    ((words.drop 28).take 5 = ["להיות", "בתוכה", "ואפילו", "בערב", "שבת"]) ∧
    (1 ≤ d → d ≤ 7 → 7 - d ≤ 6 ∧ (d = 6 → 7 - d = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p s : Nat) :
    ((words.drop 68).take 4 = ["כל", "שסמוכה", "לפורים", "מאחריה"]) ∧
    (p < s → s ≤ p + 7 → 0 < s - p ∧ s - p ≤ 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SpecialSabbathPlacement
