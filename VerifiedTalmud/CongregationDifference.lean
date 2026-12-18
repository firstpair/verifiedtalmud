import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 8:2:9. Rabbi Yehuda counts converts as an additional congregation beyond the three shared categories.
MODEL: Consider the four listed categories only. For a selection let n≤3 count common categories, c≤1 the additional category and x the count recognized. Let y select Rabbi Yehuda.
-/
namespace Talmud.CongregationDifference
open Catalog

def test (v : Person) (y : Prop) (n c x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (n≤3 ∧ c≤1 ∧ (y → x=n+c) ∧ (¬y → x=n))

def attribution9 : List String := ["אָמַר", "רִבִּי", "חִינְנָא.", "מַתְנִיתָא", "דְלָא", "כְרִבִּי", "יוּדָה.", "דְּרִבִּי", "יוּדָה", "אָמַר.", "אַרְבָּעָה", "קְהִילּוֹת", "אִינּוּן", "קָהָל.", "קְהַל", "כֹּהֲנִים.", "קְהַל", "לְוִיִים.", "קְהַל", "יִשְׂרָאֵל.", "קְהַל", "גֵּרִים.", "מֵתִיבִין", "דְּרִבִּי", "יוּדָה.", "וְהָכְתִיב", "לא", "יָבוֹא", "פְצוּעַ", "דַּכָּא", "פְּסוּל", "גּוּף", "אִינּוּן.", "וְהָכְתִיב", "בָּנִים", "אֲשֶׁר", "יִוָּלְדוּ", "לָהֶם", "דּוֹר", "שְׁלִישִׁי", "יָבֹא", "לָהֶם.", "בַּעֲשֵׂה", "אִינּוּן.", "וְרַבָּנִין", "אָמְרִין.", "שְׁלֹשָׁה", "קְהִילּוֹת", "אִינּוּן.", "קְהַל", "כֹּהֲנִים.", "קְהַל", "לְוִיִים.", "קְהַל", "יִשְׂרָאֵל.", "לא", "יָבֹא.", "לא", "יָבֹא.", "לא", "יָבֹא."]

def participant (p : Person) : Bool :=
  if p = «hinena-congregations» then decide ((attribution9.drop 1).take 2 = ["רִבִּי", "חִינְנָא."]) else
  false

theorem criterion (n c a b : Nat) (q : test «rabbi-yehudah-b-ilai» True n c a) (k : test «rabbi-yehudah-b-ilai» False n c b) :
    (participant «hinena-congregations» = true) ∧
    (a-b=c ∧ a≤b+1) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (n c x : Nat) (q : test «rabbi-yehudah-b-ilai» True n c x) :
    (participant «hinena-congregations» = true) ∧
    ((x=4 ↔ n=3 ∧ c=1) ∧ (test «rabbi-yehudah-b-ilai» False n c x ↔ c=0)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.CongregationDifference
