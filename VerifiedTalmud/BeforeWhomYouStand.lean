import VerifiedTalmud.Catalog
/-! 1:1:8–9. A true flag denotes the Creator and a false flag the human judge. Let d be the year of the destruction and y the year of removal in one count. -/
namespace Talmud.BeforeWhomYouStand
open Catalog

def paragraph8 : List String := ["רִבִּי", "עֲקִיבָה", "כַּד", "הֲוָה", "בַּר", "נַשׁ", "אֲזַל", "בָּעֵי", "מֵידוֹן", "קוֹמֵיהּ", "הֲוָה", "אֲמַר", "לֵיהּ.", "הֲווּ", "יוֹדְעִין", "לִפְנֵי", "מִי", "אֲתֶּם", "עוֹמְדִין.", "לִפְנֵי", "מִי", "שֶׁאָמַר", "וְהָיָה", "הָעוֹלָם.", "שֶׁנֶּאֱמַר", "וְעָמְדוּ", "שְׁנֵי", "הָאֲנָשִׁים", "אֲשֶׁר", "לָהֶם", "הָרִיב", "לִפְנֵי", "יי.", "וְלֹא", "לִפְנֵי", "עֲקִיבָה", "בֶּן", "יוֹסֵף."]
def paragraph9 : List String := ["תַּנֵּי.", "קוֹדֶם", "לְאַרְבָּעִים", "שָׁנָה", "עַד", "שֶׁלֹּא", "חָרֵב", "הַבַּיִת", "נִיטְלוּ", "דִינֵי", "נְפָשׁוֹת", "וּבִימֵי", "שִׁמְעוֹן", "בֶּן", "שֶׁטַח", "נִיטְלוּ", "דִינֵי", "מָמוֹנוֹת.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "בְּרִיךְ", "רַחֲמָנָא", "דְּלִי", "נָא", "חֲכִים", "מֵידוֹן."]

def words : List String := paragraph8 ++ paragraph9
abbrev standsBefore (heaven : Bool) := heaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 50).take 3 = ["שִׁמְעוֹן", "בֶּן", "שֶׁטַח"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 58).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 5 = ["לִפְנֵי", "מִי", "שֶׁאָמַר", "וְהָיָה", "הָעוֹלָם."] ∧
     (words.drop 33).take 5 = ["וְלֹא", "לִפְנֵי", "עֲקִיבָה", "בֶּן", "יוֹסֵף."]) ∧
    (standsBefore h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (y d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 10 = ["קוֹדֶם", "לְאַרְבָּעִים", "שָׁנָה", "עַד", "שֶׁלֹּא", "חָרֵב", "הַבַּיִת", "נִיטְלוּ", "דִינֵי", "נְפָשׁוֹת"]) ∧
    (y + 40 = d → y < d ∧ d - y = 40) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BeforeWhomYouStand
