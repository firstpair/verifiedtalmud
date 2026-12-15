import VerifiedTalmud.Catalog
/-! 14a:9. The first flag marks that Israel has entered the land, the second that it has gone into exile. After the entry the other lands were no longer fit for reciting song over miracles done in them, until an exile. The flags are as before. Once Israel went into exile, the lands returned to their earlier fitness, so hallel would be due for the Purim miracle outside the land; this is the difficulty for Rava and Rav Naḥman. -/
namespace Talmud.OtherLandsFitForSongAfterExile
open Catalog

def words : List String := ["בין", "לרבא", "בין", "לר\"נ", "קשיא", "והא", "תניא", "משנכנסו", "לארץ", "לא", "הוכשרו", "כל", "הארצות", "לומר", "שירה", "כיון", "שגלו", "חזרו", "להכשירן", "הראשון"]

abbrev othersFitForSong (entered exiled : Bool) : Bool := !entered || exiled

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 8 = ["משנכנסו", "לארץ", "לא", "הוכשרו", "כל", "הארצות", "לומר", "שירה"]) ∧
    (othersFitForSong true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 5 = ["כיון", "שגלו", "חזרו", "להכשירן", "הראשון"]) ∧
    (othersFitForSong n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.OtherLandsFitForSongAfterExile
