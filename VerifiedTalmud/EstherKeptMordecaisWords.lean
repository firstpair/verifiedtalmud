import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:7. The first flag marks that she showed her blood to the Sages, the second that she remained bound to Mordecai’s instruction as before. She rose from Ahasuerus, immersed and sat with Mordecai. -/
namespace Talmud.EstherKeptMordecaisWords
open Catalog

def words : List String := ["ואת", "מאמר", "מרדכי", "אסתר", "עושה", "אמר", "רבי", "ירמיה", "שהיתה", "מראה", "דם", "נדה", "לחכמים", "כאשר", "היתה", "באמנה", "אתו", "אמר", "רבה", "בר", "לימא", "(משמיה", "דרב)", "שהיתה", "עומדת", "מחיקו", "של", "אחשורוש", "וטובלת", "ויושבת", "בחיקו", "של", "מרדכי"]

abbrev keepsWord (showsBlood stillWithMordecai : Bool) := showsBlood && stillWithMordecai
abbrev movesFrom : List Person := [«ahasuerus», «mordekhai»]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-lima» then decide ((words.drop 17).take 4 = ["אמר", "רבה", "בר", "לימא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "ירמיה"]) else
  if p = «esther» then decide ((words.drop 2).take 3 = ["מרדכי", "אסתר", "עושה"]) else
  if p = «mordekhai» then decide ((words.drop 0).take 3 = ["ואת", "מאמר", "מרדכי"]) else
  if p = «ahasuerus» then decide ((words.drop 25).take 3 = ["מחיקו", "של", "אחשורוש"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rabbah-b-lima» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «esther» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 8).take 5 = ["שהיתה", "מראה", "דם", "נדה", "לחכמים"]) ∧
    (keepsWord s m = true ↔ (s = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-lima» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «esther» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 23).take 6 = ["שהיתה", "עומדת", "מחיקו", "של", "אחשורוש", "וטובלת"]) ∧
    (movesFrom.head? = some «ahasuerus» ∧ movesFrom.getLast? = some «mordekhai» ∧ movesFrom.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EstherKeptMordecaisWords
