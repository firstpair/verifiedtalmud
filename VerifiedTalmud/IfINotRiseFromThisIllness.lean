import VerifiedTalmud.Catalog
/-! 7:4:3–4. The flags mark the wording “if I do not rise from this illness”, death from the illness itself, and recovery. Under “if he dies of this illness” only death from the illness validates the bill. Under “if I do not rise from this illness” any death before recovery validates the bill, even from a snake; the baraita extends the rule to one in mortal danger, and Rebbi Jacob bar Aḥa reports a case of one who died during intercourse. -/
namespace Talmud.IfINotRiseFromThisIllness
open Catalog

def paragraph3 : List String := ["אִם", "מֵת", "הַחוֹלִי", "זֶה.", "וְנָפָל", "עָלָיו", "גַּל", "אוֹ", "שֶׁנְּשָׁכוֹ", "נָחָשׁ.", "אֵינוֹ", "גֵּט.", "אֶלָּא", "מֵת", "מֵאוֹתוֹ", "הַחוֹלִי.", "אִם", "לֹא", "עָמַדְתִּי", "מֵחוֹלִי", "זֶה.", "וְנָפָל", "עָלָיו", "גַּל", "אוֹ", "שֶׁנְּשָׁכוֹ", "נָחָשׁ.", "הֲרֵי", "זֶה", "גֵּט.", "שֶׁלֹּא", "עָמַד", "מֵאוֹתוֹ", "הַחוֹלִי."]
def paragraph4 : List String := ["תַּנֵּי.", "אַף", "הַמְסוּכָּן.", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "מַעֲשֶׂה", "הָיָה", "כָהֵן", "שֶׁבָּעַל", "מֵת."]

def words : List String := paragraph3 ++ paragraph4
abbrev validGet (phrasedNotRising diedOfIllness recovered : Bool) : Bool := if phrasedNotRising then !recovered else diedOfIllness

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 38).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 10).take 6 = ["אֵינוֹ", "גֵּט.", "אֶלָּא", "מֵת", "מֵאוֹתוֹ", "הַחוֹלִי."]) ∧
    (validGet false false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 35).take 2 = ["אַף", "הַמְסוּכָּן."]) ∧
    (validGet true d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.IfINotRiseFromThisIllness
