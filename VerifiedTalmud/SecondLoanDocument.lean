import VerifiedTalmud.Catalog
/-! 9:10:3. The flag marks a second loan from the same lender. The reservation speaks of an earlier document, so a first loan has nothing to reserve. -/
namespace Talmud.SecondLoanDocument
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנַנְיָה", "קוֹמֵי", "רִבִּי", "מָנָא.", "לֵית", "הָדָא", "אָמְרָה.", "הָהֵן", "דְּיָזִיף", "מִן", "חַבְרֵיהּ", "וְחָזַר", "וְיָזִיף", "מִינֵיהּ", "צָרִיךְ", "מֵימַר.", "לְבַד", "מִן", "כַּרְטִּוסָה", "קָדֳמַיָיא", "דְּאִית", "לִי", "גַבָּךְ.", "אוֹרְחָא", "דְאִיתְּתָא", "מֵימַר.", "אֲבַד", "פֶורְנֵה", "עֲבִיד", "חוֹרָן.", "אֶלָּא", "כִי", "אוֹרְחָא", "דְבַר", "נַשָּׁא", "מֵימַר.", "אֲבַד", "כַּרְטִיסוֹ", "עֲבַד", "חוֹרָן.", "אֶלָּא", "כִי", "אֶיפְשָׁר", "יוֹדֵי", "לֵיהּ."]

abbrev mustReserve (borrowedAgain : Bool) := borrowedAgain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 5).take 1 = ["מָנָא."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 9).take 9 = ["הָהֵן", "דְּיָזִיף", "מִן", "חַבְרֵיהּ", "וְחָזַר", "וְיָזִיף", "מִינֵיהּ", "צָרִיךְ", "מֵימַר."]) ∧
    (mustReserve b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 18).take 7 = ["לְבַד", "מִן", "כַּרְטִּוסָה", "קָדֳמַיָיא", "דְּאִית", "לִי", "גַבָּךְ."]) ∧
    (mustReserve false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SecondLoanDocument
