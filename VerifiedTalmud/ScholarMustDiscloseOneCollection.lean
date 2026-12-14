import VerifiedTalmud.Catalog
/-! 2:6:13. A scholar who knows one collection and is honored as knowing two must tell them he knows one; honored for what he knows, he need say nothing. Rebbi Abbai is the Jerusalem Talmud Amora of that name. The first flag says he disclosed his knowledge, the second that his right hand is open to receive. He says it softly, with his hand open to accept the honor. -/
namespace Talmud.ScholarMustDiscloseOneCollection
open Catalog

def words : List String := ["[אִילָן", "שֶׁהוּא", "עוֹמֵד", "בְּתוֹךְ", "הַתְּחוּם", "וְנוֹפוֹ", "נוֹטֶה", "חוּץ", "לַתְּחוּם.]", "אָמַר", "[רִבִּי]", "אַבַּיי.", "תַּלְמִיד", "חָכָם", "צָרִיךְ", "לְפַרְסֵם", "אֶת", "עַצְמוֹ.", "הֵיךְ", "בַּר", "נַשׁ", "דַּחֲכַם", "חָדָא", "מֵיכְלָה", "וָאֲזִיל", "לַאֲתַר", "וְאִינּוּן", "מְיַיקְרִין", "לֵיהּ", "כַּד", "הוּא", "חֲכַם", "תְּרֵין", "מֵיכְלָה", "צָרִיךְ", "לוֹמַר", "לוֹן", "חָדָא", "מֵיכְלָא", "אֲנָא", "חַכִּים.", "רַב", "הוּנָא", "אָמַר.", "אוֹמֵר", "בְשָׂפָה", "רָפָה", "וְהַיָּמִין", "פְשׁוּטָה", "לְקַבֵּל."]

abbrev mustDisclose (knows honoredFor : Nat) : Bool := decide (honoredFor > knows)
abbrev acceptsHonor (disclosed handOpen : Bool) := disclosed && handOpen

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abbai» then decide ((words.drop 11).take 3 = ["אַבַּיי.", "תַּלְמִיד", "חָכָם"]) else
  if p = «rav-huna» then decide ((words.drop 41).take 3 = ["רַב", "הוּנָא", "אָמַר."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abbai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 12).take 5 = ["תַּלְמִיד", "חָכָם", "צָרִיךְ", "לְפַרְסֵם", "אֶת"]) ∧
    (mustDisclose 1 2 = true ∧ mustDisclose 2 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d o : Bool) :
    (inPassage «rebbi-abbai» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 44).take 5 = ["אוֹמֵר", "בְשָׂפָה", "רָפָה", "וְהַיָּמִין", "פְשׁוּטָה"]) ∧
    (acceptsHonor d o = true ↔ d = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.ScholarMustDiscloseOneCollection
