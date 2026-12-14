import VerifiedTalmud.Catalog
/-! 8:2:14–15. Sixty days before eating sacrifices and one hundred twenty before wine and corpse impurity. Compare the eight days of the last case with the seven days he says the razor cancels. -/
namespace Talmud.NazirDoubtDayCounts
open Catalog

def paragraph14 : List String := ["טָמֵא", "בְסָפֵק", "מוּחְלָט", "וַדַּאי", "אוֹכֵל", "קֳדָשִׁים", "לְאַחַר", "שִׁשִּׁים", "יוֹם", "וְשׁוֹתֶה", "יַיִן", "וּמִיטַּמֵּא", "לַמֵּתִים", "לְאַחַר", "מֵאָה", "וְעֶשְׂרִים", "יוֹם.", "טָמֵא", "וַודַּאי", "מוּחְלָט", "בְּסָפֵק", "אוֹכֵל", "בַּקֳּדָשִׁים", "לְאַחַר", "עֶשְׂרִים", "יוֹם", "וְשׁוֹתֶה", "יַיִן", "וּמִיטַּמֵּא", "לַמֵּתִים", "לְאַחַר", "מ̇דׄ", "יוֹם.", "טָמֵא", "וַדַּאי", "מוּחְלָט", "וַדַּאי", "אוֹכֵל", "בַּקֳּדָשִׁים", "לְאַחַר", "שְׁמוֹנַת", "יָמִים", "שׁוֹתֶה", "בַּיַּיִן", "וּמִיטַּמֵּא", "לַמֵּתִים", "אַחַר", "מ̇דׄ", "יוֹם."]
def paragraph15 : List String := ["אָמַר", "רִבִּי", "אַבָּמָרִי", "אַחוֹי", "דְרִבִּי", "יוֹסֵי.", "זֹאת", "אוֹמֶרֶת", "שֶׁהַתַּעַר", "סוֹתֵר", "בְּנָזִיר", "טָמֵא", "שִׁבְעָה."]

def words : List String := paragraph14 ++ paragraph15


def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-mari-the-brother-of-rebbi-yose» then decide ((words.drop 51).take 1 = ["אַבָּמָרִי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rebbi-abba-mari-the-brother-of-rebbi-yose» = true ∧
     (words.drop 6).take 3 = ["לְאַחַר", "שִׁשִּׁים", "יוֹם"] ∧
     (words.drop 13).take 4 = ["לְאַחַר", "מֵאָה", "וְעֶשְׂרִים", "יוֹם."]) ∧
    (a = 60 → b = 120 → b = 2 * a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d s : Nat) :
    (inPassage «rebbi-abba-mari-the-brother-of-rebbi-yose» = true ∧
     (words.drop 39).take 3 = ["לְאַחַר", "שְׁמוֹנַת", "יָמִים"] ∧
     (words.drop 57).take 5 = ["שֶׁהַתַּעַר", "סוֹתֵר", "בְּנָזִיר", "טָמֵא", "שִׁבְעָה."]) ∧
    (d = 8 → s = 7 → d = s + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NazirDoubtDayCounts
