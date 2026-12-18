import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:1:12. Count the cut and the uncovering. A true flag marks Rabbi Akiva’s view that doubled wording adds something. On Rabbi Yishmael’s view another source is sought, which Rabbi Yehuda bar Pazi supplies. -/
namespace Talmud.TwoCuttings
open Catalog

def words : List String := ["הִמּוֹל", "יִמּוֹל.", "גְּזֵירָה", "לִשְׁתֵּי", "מִילוֹת.", "אֶחָד", "לְמִילָה", "וְאֶחָד", "לִפְרִיעָה.", "אַחַת", "לִפְרִיעָה", "וְאַחַת", "לְצִיצִין.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה", "דוּ", "אָמַר.", "לְשׁוֹנוֹת", "רִיבּוּיִין", "הֵן.", "כְּרִבִּי", "יִשְׁמָעֵאל", "דּוּ", "אָמַר.", "לְשׁוֹנוֹת", "כְּפוּלִין", "הֵן.", "הַתּוֹרָה", "דִיבְּרָה", "כְדַרְכָּהּ.", "הָלוֹךְ", "הָלַכְתָּ.", "כִּי", "נִכְסֹף", "נִכְסַפְתָּ.", "גָּנֹב", "גּוּנַּבְתִי.", "מְנָלָן.", "אָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי.", "אָז", "אָמְרָה", "חֲתַן", "דָּמִים", "לַמּוּלוֹת.", "מִיכָּן", "לִשְׁתֵּי", "מִילוֹת.", "אַחַת", "לְמִילָה", "וְאַחַת", "לִפְרִיעָה.", "אַחַת", "לְמִילָה", "וְאַחַת", "לְצִיצִין.", "רַב", "אָמַר.", "הִמּוֹל", "יִמּוֹל.", "מִיכָּן", "לְנוֹלָד", "כְּשֶׁהוּא", "מָהוּל", "שֶׁצָּרִיךְ", "לְהַטִּיף", "מִמֶּנּוּ", "דַם", "בְּרִית.", "הִמּוֹל", "יִמּוֹל.", "מִיכָּן", "לְיִשְׂרָאֵל", "עָרֵל", "שֶׁלֹּא", "יִמּוֹל", "עַד", "שֶׁיִּמּוֹל.", "וְאֵין", "צָרִיךְ", "לוֹמַר", "גּוֹי", "עָרֵל.", "אָמַר", "רִבִּי", "לֵוִי.", "כְּתִיב", "וְאַתָּה", "אֶת", "בְּרִיתִי", "תִשְׁמוֹר.", "אַתָּה", "וְכָל", "כְּיוֹצֵא", "בָךְ."]

abbrev derives (inclusive : Bool) := inclusive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 42).take 3 = ["יוּדָה", "בַּר", "פָּזִי."]) else
  if p = «rabbi-akiva» then decide ((words.drop 15).take 2 = ["כְּרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 22).take 2 = ["כְּרִבִּי", "יִשְׁמָעֵאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 61).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-levi» then decide ((words.drop 89).take 2 = ["רִבִּי", "לֵוִי."]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rav» = true ∧
     participant «rabbi-levi» = true) ∧
    ((inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 7 = ["גְּזֵירָה", "לִשְׁתֵּי", "מִילוֹת.", "אֶחָד", "לְמִילָה", "וְאֶחָד", "לִפְרִיעָה."]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Bool) :
    (participant «rav» = true ∧
     participant «rabbi-levi» = true) ∧
    ((inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 3 = ["לְשׁוֹנוֹת", "רִיבּוּיִין", "הֵן."] ∧
     (words.drop 26).take 3 = ["לְשׁוֹנוֹת", "כְּפוּלִין", "הֵן."]) ∧
    (derives i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoCuttings
