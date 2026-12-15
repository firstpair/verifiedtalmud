import VerifiedTalmud.Catalog
/-! 1:1:25. The flags mark that the judge absolved the innocent party and condemned the guilty one. The verse counts a correct judgment as kindness to both: to the innocent, whose money is returned, and to the guilty, whose robbery is taken from his hands. Rebbi Abbahu notes that judgment is said twice in the passage, quoting “Truth and judgment of peace judge in your gates”; the model lists the two words of judgment in that verse, ומשפט and שפטו. -/
namespace Talmud.JudgingRightlyIsKindnessToBoth
open Catalog

def words : List String := ["דָּן", "אֵת", "הַדִּין", "זִיכָּה", "לַהַזַכַּיי", "חִיֵיב", "לַחַיָיב.", "מַעֲלֶה", "עָלָיו", "הַכָּתוֹב", "כִּילּוּ", "עָשָׂה", "צְדָקָה", "עִם", "הַזַכַּיי", "וְכִילּוּ", "עָשָׂה", "צְדָקָה", "עִם", "הַחַיָיב.", "צְדָקָה", "עִם", "הַזַכַּיי.", "שֶׁהֶחֱזִיר", "לוֹ", "מָמוֹנוֹ.", "וְעִם", "הַחַיָיב.", "שֶׁהוֹצִיא", "גְזֵילוֹ", "מִתַּחַת", "יָדוֹ.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "מִשְׁפָּט", "מִשְׁפָּט", "אֲמוּרִין", "בַּפָּרָשָׁה.", "אֱמֶת", "וּמִשְׁפַּט", "שָׁלוֹם", "שִׁפְטוּ", "בְּשַׁעֲרֵיכֶם."]

abbrev kindnesses (absolvedInnocent condemnedGuilty : Bool) : Nat := (if absolvedInnocent then 1 else 0) + (if condemnedGuilty then 1 else 0)
abbrev judgmentWords : List String := ["ומשפט", "שפטו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 33).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 7).take 8 = ["מַעֲלֶה", "עָלָיו", "הַכָּתוֹב", "כִּילּוּ", "עָשָׂה", "צְדָקָה", "עִם", "הַזַכַּיי"]) ∧
    (kindnesses true true = 2 ∧ kindnesses true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 35).take 3 = ["מִשְׁפָּט", "מִשְׁפָּט", "אֲמוּרִין"]) ∧
    (judgmentWords.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgingRightlyIsKindnessToBoth
