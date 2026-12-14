import VerifiedTalmud.Catalog
/-! 7:5:4. The flag marks that he set them before one another. Rabbi Yuda bar Shalom, who reports the case, has no catalog entry. The spelling שמי is taken as the amora listed in the catalog as Rebbi Shammai. -/
namespace Talmud.PortersAndTheShopkeeper
open Catalog

def words : List String := ["הָדָא", "דְתֵימַר", "בְּשֶׁלֹּא", "הֶעֱמִידוֹ", "עִמּוֹ.", "אֲבָל", "הֶעֱמִידוֹ", "עִמּוֹ", "אֵין", "בַּעַל", "הַבַּיִת", "חַיָיב", "כְּלוּם.", "כְּהָדָא", "דָמַר", "רִבִּי", "יוּדָה", "בַּר", "שָׁלוֹם.", "סָמְכוֹן", "כַּתָּפַיָיא", "גַבֵּי", "קַפֵּילַיָיא.", "אֲתוֹן.", "וְאַפְקוֹן", "דְּלָא", "יְהַב", "לוֹן.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "שַׁמַּי.", "מִמָּה", "דְאִילּוּ", "הֲווֹן", "קַפֵּילַיָיא", "יֵימַר", "מְסַבּוֹת", "לֵית", "סוֹפֵיהוֹן", "דְּאִילֵּין", "וְאִילֵּין", "מֵיסַב", "אֶלָּא", "יִסְבּוּן", "מִכְּבָר."]

abbrev ownerLiable (broughtTogether : Bool) := !broughtTogether
abbrev heardBy (reported : Bool) : Option Person := if reported then some «rebbi-shammai» else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-shammai» then decide ((words.drop 31).take 2 = ["רִבִּי", "שַׁמַּי."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rebbi-shammai» = true ∧
     (words.drop 5).take 8 = ["אֲבָל", "הֶעֱמִידוֹ", "עִמּוֹ", "אֵין", "בַּעַל", "הַבַּיִת", "חַיָיב", "כְּלוּם."]) ∧
    (ownerLiable t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rebbi-shammai» = true ∧
     (words.drop 28).take 5 = ["אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "שַׁמַּי."]) ∧
    (heardBy true = some «rebbi-shammai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PortersAndTheShopkeeper
