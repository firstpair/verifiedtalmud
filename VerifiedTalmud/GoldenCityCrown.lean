import VerifiedTalmud.Catalog
/-! 9:15:5. A true flag marks a wife who gave up what Rabbi Akiva’s wife gave up. The reply measures the gift by that sacrifice alone. She sold her braids so that her husband could study Torah. -/
namespace Talmud.GoldenCityCrown
open Catalog

def words : List String := ["אֵילּוּ", "הֵן", "עֲטָרוֹת", "כַּלּוֹת.", "זוֹ", "עִיר", "שֶׁלְּזָהָב.", "רִבִּי", "עֲקִיבָה", "עָשָׂה", "לְאִשְׁתּוֹ", "עִיר", "שֶׁלְּזָהָב.", "וּקְנִיאַת", "בָּהּ", "אִיתְּתֵיהּ", "דְּרַבָּן", "גַּמְלִיאָל.", "אֲמַר", "לָהּ.", "מַה", "הֲוֵית", "עַבְדָּת", "הֵיךְ", "מַה", "דַהֲוָות", "עַבְדָּה.", "דַּהֲוָות", "מְזַבְּנָה", "קְלִיעֲתָא", "דְשַׂעֲרָהּ", "וִיהֲבַה", "לֵיהּ", "וְהוּא", "לָעֵי", "בְאוֹרַיתָא."]

abbrev deserves (sacrificed : Bool) := sacrificed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["עֲקִיבָה"]) else
  if p = «rabban-gamliel» then decide ((words.drop 16).take 2 = ["דְּרַבָּן", "גַּמְלִיאָל."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 13).take 5 = ["וּקְנִיאַת", "בָּהּ", "אִיתְּתֵיהּ", "דְּרַבָּן", "גַּמְלִיאָל."]) ∧
    (deserves a ≠ deserves b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 27).take 9 = ["דַּהֲוָות", "מְזַבְּנָה", "קְלִיעֲתָא", "דְשַׂעֲרָהּ", "וִיהֲבַה", "לֵיהּ", "וְהוּא", "לָעֵי", "בְאוֹרַיתָא."]) ∧
    (deserves a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GoldenCityCrown
