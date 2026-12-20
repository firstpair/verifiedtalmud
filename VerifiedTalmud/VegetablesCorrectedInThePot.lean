import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:3:3. Model the forgotten preparation in the house of Assi as one outstanding obligation. Assume an effective correction in the pot satisfies it even after cooking. For cooked vegetables compare completion of the correction with acceptance of a claim about the source of a gift. The incident gives no quantity. Vary the small-portion condition independently. -/
namespace Talmud.VegetablesCorrectedInThePot
open Catalog

def words : List String := ["אִילֵּין", "דְּבֵית", "אַסִּי", "בִּשְּׁלוּן", "יֶרֶק", "אִנְשׁוּן", "מְתַקְּנֵתֵיהּ", "סְלַק", "גַּמְלִיאֵל", "זוּגָה", "וְתַקְּנֵיהּ", "מִן", "גַּוְא", "לָפַּסָּא."]
def context8s3p1 : List String := ["משנה:", "נֶאֱמָנִין", "עַל", "הַחִטִּים", "וְאֵינָן", "נֶאֱמָנִין", "לֹא", "עַל", "הַקֶּמַח", "וְלֹא", "עַל", "הַפַּת.", "נֶאֱמָנִין", "עַל", "הַשְּׂעוֹרָה", "שֶׁל", "אוֹרֶז", "וְאֵינָן", "נֶאֱמָנִין", "עָלָיו", "בֵּין", "חַי", "בֵּין", "מְבוּשָׁל.", "נֶאֱמָנִין", "עַל", "הַפוּל", "וְאֵינָן", "נֶאֱמָנִין", "עַל", "הַגְּרִיסִין", "בֵּין", "חַיִין", "בֵּין", "מְבוּשָׁלִין.", "נֶאֱמָנִין", "עַל", "הַשֶּׁמֶן", "לוֹמַר", "שֶׁל", "מַעֲשֵׂר", "עָנִי", "וְאֵינָן", "נֶאֱמָנִין", "עָלָיו", "לוֹמַר", "שֶׁל", "זֵיתֵי", "נִיקּוּף", "הוּא.", "נֶאֱמָנִין", "עַל", "יֶרֶק", "חַי", "וְאֵינָן", "נֶאֱמָנִין", "עַל", "הַמְבוּשָּׁל", "אֶלָּא", "אִם", "כֵּן", "הָיָה", "לוֹ", "דָבָר", "מְמוּעָט", "שֶׁכֵּן", "דֶּרֶךְ", "בַּעַל", "הַבַּיִת", "לִהְיוֹת", "מוֹצִיא", "מִלָּפַּסּוֹ."]


def corrected (before inPot : Bool) := before || inPot
def credible (cooked small : Bool) := !cooked || small

def inPassage (p : Person) : Bool :=
  if p = «house-of-assi-peah» then decide ((words.drop 1).take 2 = ["דְּבֵית", "אַסִּי"]) else
  if p = «gamliel-the-twin» then decide ((words.drop 8).take 2 = ["גַּמְלִיאֵל", "זוּגָה"]) else
  false

theorem forgottenStep (done : Bool) :
    (inPassage «house-of-assi-peah» = true ∧
     inPassage «gamliel-the-twin» = true ∧
     (words.drop 3).take 4 = ["בִּשְּׁלוּן", "יֶרֶק", "אִנְשׁוּן", "מְתַקְּנֵתֵיהּ"] ∧
     (words.drop 10).take 4 = ["וְתַקְּנֵיהּ", "מִן", "גַּוְא", "לָפַּסָּא."]) ∧
    (corrected done true ≠ corrected done false ↔ done = false) := by
  refine ⟨by decide, ?_⟩
  cases done <;> decide

theorem twoQuestions (small : Bool) :
    (inPassage «house-of-assi-peah» = true ∧
     inPassage «gamliel-the-twin» = true ∧
     (context8s3p1.drop 50).take 15 = ["נֶאֱמָנִין", "עַל", "יֶרֶק", "חַי", "וְאֵינָן", "נֶאֱמָנִין", "עַל", "הַמְבוּשָּׁל", "אֶלָּא", "אִם", "כֵּן", "הָיָה", "לוֹ", "דָבָר", "מְמוּעָט"] ∧
     (words.drop 5).take 9 = ["אִנְשׁוּן", "מְתַקְּנֵתֵיהּ", "סְלַק", "גַּמְלִיאֵל", "זוּגָה", "וְתַקְּנֵיהּ", "מִן", "גַּוְא", "לָפַּסָּא."]) ∧
    (corrected false true ≠ credible true small ↔ small = false) := by
  refine ⟨by decide, ?_⟩
  cases small <;> decide

end Talmud.VegetablesCorrectedInThePot
