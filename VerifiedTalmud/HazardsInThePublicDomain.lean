import VerifiedTalmud.Catalog
/-! 30a:3. The flag says whether the hazard reached the public domain. Water, a hidden thorn, hidden glass, a thorn fence and a fallen wall. -/
namespace Talmud.HazardsInThePublicDomain
open Catalog

def words : List String := ["מתני׳", "השופך", "מים", "ברה\"ר", "והוזק", "בהן", "אחר", "חייב", "בנזקו", "המצניע", "את", "הקוץ", "ואת", "הזכוכית", "והגודר", "את", "גדרו", "בקוצים", "וגדר", "שנפל", "לרה\"ר", "והוזקו", "בהן", "אחרים", "חייב", "בנזקן:"]

abbrev hazards2372 : List String := ["water","hidden thorn","hidden glass","thorn fence","fallen wall"]
abbrev liable2372 (publicDomain : Bool) : Bool := publicDomain

theorem textualCase  :
    ((words.drop 1).take 8 = ["השופך", "מים", "ברה\"ר", "והוזק", "בהן", "אחר", "חייב", "בנזקו"]) ∧
    (liable2372 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 12 = ["המצניע", "את", "הקוץ", "ואת", "הזכוכית", "והגודר", "את", "גדרו", "בקוצים", "וגדר", "שנפל", "לרה\"ר"]) ∧
    (hazards2372.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HazardsInThePublicDomain
