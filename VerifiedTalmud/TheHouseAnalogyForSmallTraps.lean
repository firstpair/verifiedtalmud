import VerifiedTalmud.Catalog
/-! 5:9:7. The opening mishna contrasts protection for communal peace with Rabbi Yose’s ordinary robbery classification. Apply that dispute to large traps as the gloss directs. Treat small traps as the house case under either position. The label records the comparison without adding a remedy. -/
namespace Talmud.TheHouseAnalogyForSmallTraps
open Catalog

def words : List String := ["מְצוּדוֹת", "חַיָּה", "וְעוֹפוֹת", "כול׳.", "הָדָא", "דְאַתְּ", "אָמַר", "בְּאִילֵּין", "רַבְרְבָתָא.", "אֲבַל", "בְּאִילֵּין", "דַּקִּיקָתָא", "כְּמָאן", "דְּאִינּוּן", "בְּגַו", "בֵּייתֵיהּ."]

inductive Basis1056 where
  | peace | ordinary | household
  deriving DecidableEq
open Basis1056
def basis1056 (small yose : Bool) := if small then household else if yose then ordinary else peace

theorem textualCase (s : Bool) :
    ((words.drop 0).take 9 = ["מְצוּדוֹת", "חַיָּה", "וְעוֹפוֹת", "כול׳.", "הָדָא", "דְאַתְּ", "אָמַר", "בְּאִילֵּין", "רַבְרְבָתָא."]) ∧
    (basis1056 s true ≠ basis1056 s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s y : Bool) :
    ((words.drop 9).take 7 = ["אֲבַל", "בְּאִילֵּין", "דַּקִּיקָתָא", "כְּמָאן", "דְּאִינּוּן", "בְּגַו", "בֵּייתֵיהּ."]) ∧
    (basis1056 s y = household ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

end Talmud.TheHouseAnalogyForSmallTraps
