import VerifiedTalmud.Catalog
/-! 19a:10–11. Count days before Shabbat. White garments went three days before; coloured ones even on the eve, counted as zero. Rabbi Tzadok and Rabban Shimon ben Gamliel are left unnamed because of namesakes. Abaye says to hand over and take back by measure. A longer garment was stretched and a shorter one shrunk. -/
namespace Talmud.LaundryBeforeShabbat
open Catalog

def paragraph10 : List String := ["אמר", "רבן", "שמעון", "בן", "גמליאל", "נוהגין", "היו", "וכו':", "תניא", "א\"ר", "צדוק", "כך", "היה", "מנהגו", "של", "בית", "רבן", "גמליאל", "שהיו", "נותנין", "כלי", "לבן", "לכובס", "ג'", "ימים", "קודם", "לשבת", "וצבועים", "אפילו", "בע\"ש", "ומדבריהם", "למדנו", "שהלבנים", "קשים", "לכבסן", "יותר", "מן", "הצבועין"]
def paragraph11 : List String := ["אביי", "הוה", "יהיב", "ליה", "ההוא", "מנא", "דצביעא", "לקצרא", "אמר", "ליה", "כמה", "בעית", "עילויה", "א\"ל", "כדחיורא", "אמר", "ליה", "כבר", "קדמוך", "רבנן", "אמר", "אביי", "האי", "מאן", "דיהיב", "מנא", "לקצרא", "במשחא", "ניתיב", "ליה", "ובמשחא", "נשקול", "מיניה", "דאי", "טפי", "אפסדיה", "דמתחיה", "ואי", "בציר", "אפסדיה", "דכווציה:"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 16).take 2 = ["רבן", "גמליאל"]) else
  if p = «abaye» then decide ((words.drop 38).take 2 = ["אביי", "הוה"]) else
  false

theorem textualCase (white coloured : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 32).take 6 = ["שהלבנים", "קשים", "לכבסן", "יותר", "מן", "הצבועין"]) ∧
    (white = 3 → coloured = 0 → coloured < white) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (given back : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 71).take 8 = ["דאי", "טפי", "אפסדיה", "דמתחיה", "ואי", "בציר", "אפסדיה", "דכווציה:"]) ∧
    (back ≠ given → given < back ∨ back < given) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LaundryBeforeShabbat
