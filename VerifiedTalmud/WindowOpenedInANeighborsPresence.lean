import VerifiedTalmud.Catalog
/-! 3:10:3–4. The first flag marks that he stood there and the second that he can say he only wanted to amuse himself. A second catalog entry with the same Hebrew name has been merged into this one. The first flag marks a window that can establish a right of possession and the second an opening of a drill hole. -/
namespace Talmud.WindowOpenedInANeighborsPresence
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "תַּנֵּי", "תַמָּן.", "הַפּוֹתֵחַ", "חַלּוֹן", "בְּכוֹתֶל", "חֲצֵירוֹ", "בְּמַעֲמַד", "חֲבֵירוֹ.", "(ד̇", "אַמּוֹת)", "[רִבִּי", "אוֹמֵר].", "פּוֹחֵת", "בִּשְׂמֹאל", "נוֹעֵל", "בְּיָמִין.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "עוֹמֵד", "שָׁם.", "יְכִיל", "מֵימַר", "לֵיהּ.", "הֲוִינָא", "בְעִית", "לְעִי.", "הָיָה", "מוֹשִׁיט", "לוֹ", "צְרוֹרוֹת.", "יְכִיל", "מֵימַר", "לֵיהּ.", "מְגָחֵךְ", "הֲוִינָא", "בָּאוּ", "גַבְרָא."]
def paragraph4 : List String := ["הָיוּ", "חֲמִשָּׁה", "פְתָחִים", "זֶה", "לִפְנִים", "מִזֶּה", "שִׁיעוּר", "כּוּלָּן", "כִּמְלוֹא", "מַקְדֵּחַ.", "וְדָא", "מְסַיְיעָא", "לְמָאן", "דָּמְרִין", "בַּנָּאֵי.", "חַלּוֹן", "שֶׁהִיא", "פְתוּחָה", "לְאִיסְטִיב", "לֹא", "נַעֲשֵׂית", "אֶלָּא", "לְהַכְנִיס", "אֶת", "הָאוֹרָה.", "מִכֵּיוָן", "שֶׁאֵין", "לָהּ", "חֲזָקָה", "אֵינָהּ", "מֵבִיאָה", "אֶת", "הַטּוּמְאָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev presenceConsents (present excuse : Bool) := present && !excuse
abbrev bringsImpurity (hasHazaqa drillHole : Bool) := hasHazaqa && drillHole

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 2).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 21).take 11 = ["הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "עוֹמֵד", "שָׁם.", "יְכִיל", "מֵימַר", "לֵיהּ.", "הֲוִינָא", "בְעִית", "לְעִי."]) ∧
    (presenceConsents p true = false ∧ (presenceConsents p false = p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 68).take 8 = ["מִכֵּיוָן", "שֶׁאֵין", "לָהּ", "חֲזָקָה", "אֵינָהּ", "מֵבִיאָה", "אֶת", "הַטּוּמְאָה."]) ∧
    (bringsImpurity false d = false ∧ (bringsImpurity h d = true ↔ h = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.WindowOpenedInANeighborsPresence
