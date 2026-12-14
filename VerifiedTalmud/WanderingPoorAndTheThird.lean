import VerifiedTalmud.Catalog
/-! 8:5:3–4. Let a be the small customary gift, which is positive, and g what he is given. Let p be the price and t its third. -/
namespace Talmud.WanderingPoorAndTheThird
open Catalog

def paragraph3 : List String := ["תַּנַּי", "הַמְסַבְּבִין", "עַל", "הַפְּתָחִים", "אֵין", "נִזְקָקִין", "לָהֶן", "לְכָל", "דָּבָר.", "אָמַר", "רִבִּי", "יוֹנָה", "וּבִלְחוּד", "דְּלֹא", "יִפְחוֹת", "לֵיהּ", "מִן", "אגרון", "דִּילֵיהּ."]
def paragraph4 : List String := ["הָכָא", "אַתְּ", "אֲמַר", "אֵין", "פּוֹחֲתִין", "לָעֲנִיִים", "בַּגּוֹרֶן.", "וְכָא", "אַתְּ", "אֲמַר", "אֵין", "פּוֹחֲתִין", "לְעָנִי", "הָעוֹבֵר", "מִמָּקוֹם", "לְמָקוֹם.", "רַב", "הוּנָא", "אָמַר", "צֵא", "מֵהֶן", "שְׁלִישׁ", "לִיצִיאָה.", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "מַפִּיק", "לְאִילֵּין", "נַחְתּוֹמָיָא", "כְּהָדָא", "דְּרַב", "הוּנָא", "וּבִלְחוּד", "כְּהָדֵין", "שֵׁיעוּרָא."]

def words : List String := paragraph3 ++ paragraph4


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 9).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) else
  if p = «rav-huna» then decide ((words.drop 35).take 3 = ["רַב", "הוּנָא", "אָמַר"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 42).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem textualCase (a g : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 7 = ["וּבִלְחוּד", "דְּלֹא", "יִפְחוֹת", "לֵיהּ", "מִן", "אגרון", "דִּילֵיהּ."]) ∧
    (0 < a → a ≤ g → 0 < g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p t : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 38).take 4 = ["צֵא", "מֵהֶן", "שְׁלִישׁ", "לִיצִיאָה."]) ∧
    (p = 3 * t → p - t = 2 * t) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WanderingPoorAndTheThird
