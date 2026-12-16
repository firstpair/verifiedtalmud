import VerifiedTalmud.Catalog
/-! 17b:10. Use half-units of payment per whole unit of loss. The first opinion awards full damages for wing contact and half for wind. Sumkhos awards full for wind. For indirect damage the difference is one half-unit for every unit lost. This representation preserves odd amounts without rounding. -/
namespace Talmud.WingContactAndWindInTheTwoBaraitot
open Catalog

def words : List String := ["ת\"ר", "תרנגולין", "שהיו", "מפריחין", "ממקום", "למקום", "ושברו", "כלים", "בכנפיהן", "משלם", "נזק", "שלם", "ברוח", "שבכנפיהן", "משלמין", "חצי", "נזק", "סומכוס", "אומר", "נזק", "שלם", "תניא", "אידך", "תרנגולין", "שהיו", "מהדסין", "ע\"ג", "עיסה", "ועל", "גבי", "פירות", "וטינפו", "או", "ניקרו", "משלם", "נזק", "שלם", "העלו", "עפר", "או", "צרורות", "משלמין", "חצי", "נזק", "סומכוס", "אומר", "נזק", "שלם"]

abbrev award125 (sumkhos direct : Bool) (loss : Nat) := if sumkhos || direct then 2*loss else loss

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 17).take 1 = ["סומכוס"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 6).take 6 = ["ושברו", "כלים", "בכנפיהן", "משלם", "נזק", "שלם"] ∧
     (words.drop 12).take 9 = ["ברוח", "שבכנפיהן", "משלמין", "חצי", "נזק", "סומכוס", "אומר", "נזק", "שלם"]) ∧
    (award125 false true n = award125 true false n ∧ award125 false true n = 2 * award125 false false n) := by
  refine ⟨by decide, ?_⟩
  simp [award125]

theorem consequence (n : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 37).take 11 = ["העלו", "עפר", "או", "צרורות", "משלמין", "חצי", "נזק", "סומכוס", "אומר", "נזק", "שלם"]) ∧
    (award125 true false n - award125 false false n = n) := by
  refine ⟨by decide, ?_⟩
  simp [award125]; omega

end Talmud.WingContactAndWindInTheTwoBaraitot
