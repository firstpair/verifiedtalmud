import VerifiedTalmud.Catalog
/-! 108a:18–20. The flags mark that the barrel holds wine and that it stands among vinegar. Its fragrance is noticed only there: Noah was righteous only by comparison. Rabbi Oshaya’s parable for Reish Lakish (perfume in filth) points the other way. Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. The flags mark that the son is alive and that the canopy was made for him. When the son died, what was made only for him was dismantled; so with animals created for man. -/
namespace Talmud.WineAmongVinegarAndTheCanopy
open Catalog

def paragraph18 : List String := ["א\"ר", "חנינא", "משל", "דרבי", "יוחנן", "למה", "הדבר", "דומה", "לחבית", "של", "יין", "שהיתה", "מונחת", "במרתף", "של", "חומץ", "במקומה", "ריחה", "נודף", "שלא", "במקומה", "אין", "ריחה", "נודף", "א\"ר", "אושעיא", "משל", "דריש", "לקיש", "למה", "הדבר", "דומה", "לצלוחית", "של", "פלייטון", "שהיתה", "מונחת", "במקום", "הטנופת", "במקומה", "ריחה", "נודף", "וכ\"ש", "במקום", "הבוסם"]
def paragraph19 : List String := ["(בראשית", "ז,", "כג)", "וימח", "את", "כל", "היקום", "אשר", "על", "פני", "האדמה", "אם", "אדם", "חטא", "בהמה", "מה", "חטאה"]
def paragraph20 : List String := ["תנא", "משום", "רבי", "יהושע", "בן", "קרחה", "משל", "לאדם", "שעשה", "חופה", "לבנו", "והתקין", "מכל", "מיני", "סעודה", "לימים", "מת", "בנו", "עמד", "(ובלבל)", "[ופזר]", "את", "חופתו", "אמר", "כלום", "עשיתי", "אלא", "בשביל", "בני", "עכשיו", "שמת", "חופה", "למה", "לי", "אף", "הקב\"ה", "אמר", "כלום", "בראתי", "בהמה", "וחיה", "אלא", "בשביל", "אדם", "עכשיו", "שאדם", "חוטא", "בהמה", "וחיה", "למה", "לי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev wineNoticed (isWine amongVinegar : Bool) : Bool := isWine && amongVinegar
abbrev keepsCanopy (sonAlive madeForSon : Bool) : Bool := sonAlive || !madeForSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["א\"ר", "חנינא", "משל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["דרבי", "יוחנן", "למה"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 24).take 2 = ["א\"ר", "אושעיא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 2 = ["דריש", "לקיש"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 65).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (w v : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 8).take 6 = ["לחבית", "של", "יין", "שהיתה", "מונחת", "במרתף"]) ∧
    (wineNoticed w v = true ↔ w = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases v <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 88).take 5 = ["אלא", "בשביל", "בני", "עכשיו", "שמת"]) ∧
    (keepsCanopy s m = false ↔ s = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.WineAmongVinegarAndTheCanopy
