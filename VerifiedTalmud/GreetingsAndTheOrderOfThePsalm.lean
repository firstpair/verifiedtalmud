import VerifiedTalmud.Catalog
/-! 54a:9. Compare the greeting of Boaz with the reapers’ reply. Use the final clause of the explanation as the reason introduced by because. The order comparison abstracts from the connective. -/
namespace Talmud.GreetingsAndTheOrderOfThePsalm
open Catalog

def words : List String := ["והתקינו", "שיהא", "אדם", "שואל", "את", "שלום", "חברו", "בשם", "שנאמר", "(רות", "ב,", "ד)", "והנה", "בעז", "בא", "מבית", "לחם", "ויאמר", "לקוצרים", "ה'", "עמכם", "ויאמרו", "לו", "יברכך", "ה'", "ואומר", "(שופטים", "ו,", "יב)", "ה'", "עמך", "גבור", "החיל", "ואומר", "(משלי", "כג,", "כב)", "אל", "תבוז", "כי", "זקנה", "אמך", "ואומר", "(תהלים", "קיט,", "קכו)", "עת", "לעשות", "לה'", "הפרו", "תורתך", "רבי", "נתן", "אומר", "הפרו", "תורתך", "משום", "עת", "לעשות", "לה':"]

abbrev greeting := (words.drop 19).take 2
abbrev reply := (words.drop 23).take 2
abbrev verseOrder := ["time to act","breach"]
abbrev explanation := ["breach","time to act"]

def inPassage (p : Person) : Bool :=
  if p = «boaz» then decide ((words.drop 13).take 1 = ["בעז"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 51).take 2 = ["רבי", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «boaz» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 12).take 5 = ["והנה", "בעז", "בא", "מבית", "לחם"] ∧
     (words.drop 17).take 8 = ["ויאמר", "לקוצרים", "ה'", "עמכם", "ויאמרו", "לו", "יברכך", "ה'"]) ∧
    (greeting.head? = reply.getLast? ∧ greeting.head? ≠ reply.head? ∧ greeting.length = 2 ∧ reply.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «boaz» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 46).take 5 = ["עת", "לעשות", "לה'", "הפרו", "תורתך"] ∧
     (words.drop 51).take 9 = ["רבי", "נתן", "אומר", "הפרו", "תורתך", "משום", "עת", "לעשות", "לה':"]) ∧
    (explanation = verseOrder.reverse ∧ explanation ≠ verseOrder) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreetingsAndTheOrderOfThePsalm
