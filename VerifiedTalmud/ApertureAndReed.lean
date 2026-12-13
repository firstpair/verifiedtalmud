import VerifiedTalmud.Catalog
/-! 157a:5. The incident in the days of Abba Shaul ben Botnit turns on whether an opening reaches one handbreadth. Equality meets the threshold. For the measurement made with a vessel and a reed, a negative finding puts every smaller opening below the same threshold. -/
namespace Talmud.ApertureAndReed
open Catalog

def words : List String := ["מתני׳", "מפירין", "נדרים", "בשבת", "ונשאלין", "לנדרים", "שהן", "לצורך", "השבת", "ופוקקין", "את", "המאור", "ומודדין", "את", "המטלית", "ומודדין", "את", "המקוה", "ומעשה", "בימי", "אביו", "של", "רבי", "צדוק", "ובימי", "אבא", "שאול", "בן", "בטנית", "שפקקו", "את", "המאור", "בטפיח", "וקשרו", "את", "המקידה", "בגמי", "לידע", "אם", "יש", "בגיגית", "פותח", "טפח", "אם", "לאו", "ומדבריהם", "למדנו", "שפוקקין", "ומודדין", "וקושרין", "בשבת:"]

def wide (parts unit : Nat) := unit ≤ parts

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul-b-botnit» then decide ((words.drop 25).take 4 = ["אבא", "שאול", "בן", "בטנית"]) else
  false

theorem textualCase (u : Nat) :
    (inPassage «abba-shaul-b-botnit» = true ∧
     (words.drop 37).take 8 = ["לידע", "אם", "יש", "בגיגית", "פותח", "טפח", "אם", "לאו"]) ∧
    (wide u u ∧ (0 < u → ¬wide (u-1) u)) := by
  refine ⟨by decide, ?_⟩
  unfold wide
  omega

theorem consequence (a b u : Nat) :
    (inPassage «abba-shaul-b-botnit» = true ∧
     (words.drop 33).take 4 = ["וקשרו", "את", "המקידה", "בגמי"] ∧
     (words.drop 45).take 6 = ["ומדבריהם", "למדנו", "שפוקקין", "ומודדין", "וקושרין", "בשבת:"]) ∧
    (¬wide a u → b ≤ a → ¬wide b u) := by
  refine ⟨by decide, ?_⟩
  unfold wide
  omega

end Talmud.ApertureAndReed
