import VerifiedTalmud.Catalog
/-! 1:2:1. The anonymous mishna says green melon and sweet melon are not kilaim with each other; Rebbi Yehuda (taken to be Rabbi Yehuda bar Ilai, the Tanna of the Mishnah) says they are. The function returns whether a Sage counts them as kilaim. After the melons the mishna lists lettuce, endives, leeks, coriander, mustard, Egyptian pumpkin and Egyptian beans, each with its counterpart: seven pairs that are not kilaim one with the other. -/
namespace Talmud.GreenMelonAndSweetMelon
open Catalog

def words : List String := ["משנה:", "הַקִּישּׁוּת", "וְהַמֵּלָפֶּפּוֹן", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כִּלְאַיִם.", "חֲזֶרֶת", "וַחֲזֶרֶת", "גְּלִין.", "עוּלְשִׁין", "וְעוּלְשֵׁי", "שָׂדֶה.", "כָּרֵישִּׁין", "וְכָרֵישֵׁי", "שָׂדֶה.", "כּוּסְבָּר", "וְכוּסְבַּר", "שָׂדֶה.", "חַרְדָּל", "וְחַרְדַּל", "מִצְרִי.", "וּדְלַעַת", "מִצְרִית", "וְהָרוּמְצָא.", "וּפוּל", "הַמִּצְרִי", "וְחָרוּב", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה."]

abbrev kilaim (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai»)
abbrev listedPairs : List (String × String) := [("lettuce","garden lettuce"),("endives","field endives"),("leeks","field leeks"),("coriander","field coriander"),("mustard","Egyptian mustard"),("Egyptian pumpkin","ash-gourd"),("Egyptian beans","carob beans")]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "כִּלְאַיִם."]) ∧
    (kilaim «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 3 = ["חֲזֶרֶת", "וַחֲזֶרֶת", "גְּלִין."]) ∧
    (listedPairs.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreenMelonAndSweetMelon
