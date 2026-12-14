import VerifiedTalmud.Catalog
/-! 71a:3. Ranks: other lands 0, Eretz Yisrael 1, Babylonia 2; a land is “dough”, of mixed lineage, relative to a land of higher rank. Eretz Yisrael is dough relative to Babylonia; Rabbi refused to reverse this and left the matter to Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.LandsAsDoughForLineage
open Catalog

def words : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "ארצות", "עיסה", "לארץ", "ישראל", "וארץ", "ישראל", "עיסה", "לבבל", "בימי", "רבי", "בקשו", "לעשות", "בבל", "עיסה", "לארץ", "ישראל", "אמר", "להן", "קוצים", "אתם", "משימים", "לי", "בין", "עיני", "רצונכם", "יטפל", "עמכם", "ר'", "חנינא", "בר", "חמא"]

abbrev isDough (purerRank otherRank : Nat) : Bool := decide (otherRank < purerRank)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  if p = «rabi» then decide ((words.drop 16).take 1 = ["רבי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 35).take 3 = ["חנינא", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 6).take 5 = ["כל", "ארצות", "עיסה", "לארץ", "ישראל"]) ∧
    (isDough 1 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 11).take 4 = ["וארץ", "ישראל", "עיסה", "לבבל"]) ∧
    (isDough 2 1 = true ∧ isDough 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandsAsDoughForLineage
