import VerifiedTalmud.Catalog
/-! 1:3:10. Applying both directions of the classification leaves precisely the assignments on which the parched grain and its bread agree. The positive clause alone leaves a mismatch possible when the parched grain is exempt. The second clause eliminates just that assignment. -/
namespace Talmud.NewGrainAndItsBread
open Catalog

def words : List String := ["מַהוּ", "שֶׁחַיָיבִין", "עַל", "לֶחֶם", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ.", "אָמַר", "רִבִּי", "יוּדָן", "כְּתִיב", "וְלֶחֶם", "וְקָלִי", "וְכַרְמֶל", "לֹא", "תֹאכְלוּ.", "אֶת", "שֶׁחַיָיבִין", "עַל", "קָלִי", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ", "חַיָיבִין", "עַל", "לֶחֶם", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ.", "אֶת", "שֶׁאֵין", "חַיָיבִין", "עַל", "קָלִי", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ", "אֵין", "חַיָיבִין", "עַל", "לֶחֶם", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ."]

def rulings (parched bread : Bool) := (parched = true → bread = true) ∧ (parched = false → bread = false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 8).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 16).take 13 = ["אֶת", "שֶׁחַיָיבִין", "עַל", "קָלִי", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ", "חַיָיבִין", "עַל", "לֶחֶם", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ."] ∧
     (words.drop 37).take 7 = ["אֵין", "חַיָיבִין", "עַל", "לֶחֶם", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ."]) ∧
    (rulings p b ↔ p = b) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> simp [rulings]

theorem consequence (p b : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 29).take 15 = ["אֶת", "שֶׁאֵין", "חַיָיבִין", "עַל", "קָלִי", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ", "אֵין", "חַיָיבִין", "עַל", "לֶחֶם", "שֶׁלּוֹ", "מִשּׁוּם", "חָדָשׁ."]) ∧
    (((p = true → b = true) ∧ ¬rulings p b) ↔ p = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> simp [rulings]

end Talmud.NewGrainAndItsBread
