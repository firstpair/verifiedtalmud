import VerifiedTalmud.Catalog
/-! 30b:13. The Gemara inserts a word of comparison. -/
namespace Talmud.TradeAnalogy
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "כל", "שאינו", "מלמדו", "אומנות", "מלמדו", "ליסטות", "ליסטות", "ס\"ד", "אלא", "כאילו", "מלמדו", "ליסטות"]

def literal (p : Person) := if p = «rabbi-yehudah-b-ilai» then (words.drop 7).take 2 else []
def gloss := words.drop 12
theorem phrasing : gloss = "כאילו" :: literal «rabbi-yehudah-b-ilai» ∧ literal «rabbi-yehudah-b-ilai» = ["מלמדו","ליסטות"] := by decide
theorem difference : gloss ≠ literal «rabbi-yehudah-b-ilai» ∧ gloss.tail = literal «rabbi-yehudah-b-ilai» ∧
    (words.drop 5).take 2 = ["מלמדו","אומנות"] := by decide

end Talmud.TradeAnalogy
