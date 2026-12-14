import VerifiedTalmud.Catalog
/-! 85b:11. Region 1 is Tekoa, region 2 Regev across the Jordan; the flag marks Abba Shaul’s view. Tekoa ranks first on every view. Abba Shaul ranks Regev second to Tekoa; the first tanna names no second region. -/
namespace Talmud.TekoaFirstForOil
open Catalog

def words : List String := ["מתני׳", "תקוע", "אלפא", "לשמן", "אבא", "שאול", "אומר", "שניה", "לה", "רגב", "בעבר", "הירדן", "כל", "הארצות", "היו", "כשרות", "אלא", "מיכן", "היו", "מביאין"]

abbrev oilRank (region : Nat) (abbaShaulView : Bool) : Nat := if region = 1 then 1 else if region = 2 && abbaShaulView then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 4).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 1).take 3 = ["תקוע", "אלפא", "לשמן"]) ∧
    (oilRank 1 a = 1) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 4).take 8 = ["אבא", "שאול", "אומר", "שניה", "לה", "רגב", "בעבר", "הירדן"]) ∧
    (oilRank 2 true = 2 ∧ oilRank 2 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TekoaFirstForOil
