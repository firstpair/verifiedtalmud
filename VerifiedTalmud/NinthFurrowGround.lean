import VerifiedTalmud.Catalog
/-! 9:5:9. Rabbi Hoshaya proposes adding a distinct restriction on the site. With all eight other grounds present, his total of nine requires the site restriction to apply. If applicability to the past entails applicability to the future as the reply suggests, the proposed ninth ground cannot raise the earlier count alone. -/
namespace Talmud.NinthFurrowGround
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "יֵשׁ", "חוֹרֵשׁ", "תֶּלֶם", "אֶחָד", "וְחַיָיב", "עָלָיו", "מִשּׁוּם", "שְׁמוֹנֶה", "לָאוִין.", "רִבִּי", "הוֹשַׁעְיָה", "בָּעֵי.", "נִיתְנֵי", "הַחוֹרֵשׁ", "מְקוֹם", "עֲרִיפָתָהּ", "שֶׁלָּעֶגְלָה", "הֲרֵי", "תִשְׁעָה.", "אָמְרִין", "חֲבֵרַיָיא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "תִּיפְתָּר", "לְשֶׁעָבַר.", "אָמַר", "לוֹן.", "מַה", "דְאִית", "לָהּ", "לְשֶׁעָבַר", "כָּל", "שֶׁכֵּן", "לָבֹא."]

def count (existing : Nat) (site : Bool) := existing + if site then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 11).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 2).take 9 = ["יֵשׁ", "חוֹרֵשׁ", "תֶּלֶם", "אֶחָד", "וְחַיָיב", "עָלָיו", "מִשּׁוּם", "שְׁמוֹנֶה", "לָאוִין."] ∧
     (words.drop 11).take 10 = ["רִבִּי", "הוֹשַׁעְיָה", "בָּעֵי.", "נִיתְנֵי", "הַחוֹרֵשׁ", "מְקוֹם", "עֲרִיפָתָהּ", "שֶׁלָּעֶגְלָה", "הֲרֵי", "תִשְׁעָה."]) ∧
    (count 8 s = 9 ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) (prior later : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 26).take 2 = ["תִּיפְתָּר", "לְשֶׁעָבַר."] ∧
     (words.drop 30).take 7 = ["מַה", "דְאִית", "לָהּ", "לְשֶׁעָבַר", "כָּל", "שֶׁכֵּן", "לָבֹא."]) ∧
    ((prior = true → later = true) → count n prior ≤ count n later) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> cases later <;> simp [count]

end Talmud.NinthFurrowGround
