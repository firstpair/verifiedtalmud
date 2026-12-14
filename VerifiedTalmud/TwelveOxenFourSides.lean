import VerifiedTalmud.Catalog
/-! 58b:12. Divide the twelve oxen under Solomon’s sea among four directions. Sum the groups in the order of the verse cited by Rami bar Yeḥezkel. -/
namespace Talmud.TwelveOxenFourSides
open Catalog

def words : List String := ["דאמר", "רמי", "בר", "יחזקאל", "ים", "שעשה", "שלמה", "עומד", "על", "שנים", "עשר", "בקר", "שלשה", "פונים", "צפונה", "ושלשה", "פונים", "ימה", "ושלשה", "פונים", "נגבה", "ושלשה", "פונים", "מזרחה", "והים", "עליהם", "מלמעלה", "וכל", "אחוריהם", "ביתה", "הא", "למדת", "שכל", "פינות", "שאתה", "פונה", "לא", "יהו", "אלא", "דרך", "ימין", "למזרח", "מר", "אית", "ליה", "דרמי", "בר", "יחזקאל", "ומר", "לית", "ליה", "דרמי", "בר", "יחזקאל"]

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 1).take 3 = ["רמי", "בר", "יחזקאל"]) else
  if p = «king-solomon» then decide ((words.drop 6).take 1 = ["שלמה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 7).take 5 = ["עומד", "על", "שנים", "עשר", "בקר"]) ∧
    (4*n = 12 → n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rami-b-yechezkel» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 12).take 12 = ["שלשה", "פונים", "צפונה", "ושלשה", "פונים", "ימה", "ושלשה", "פונים", "נגבה", "ושלשה", "פונים", "מזרחה"]) ∧
    (a = 3 → b = 3 → c = 3 → d = 3 → a + b + c + d = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwelveOxenFourSides
