import VerifiedTalmud.Catalog
/-! 1:5:1–3. The priest and the group administering the oath are the two parties described by the singular and plural verbs. The priest was suspected. The elders regretted the need to put him under suspicion. -/
namespace Talmud.BothSidesWeepAfterTheOath
open Catalog

def paragraph1 : List String := ["משנה:", "מְסָרוּהוּ", "זִקְנֵי", "בֵית", "דִּין", "לְזִקְנֵי", "כְהוּנָּה", "הוֹלִיכּוּהוּ", "לַעֲלִיַית", "בֵּית", "אַבְטִינָס", "הִשְׁבִּיעוּהוּ", "וְנִפְטְרוּ", "וְהָלְכוּ", "לָהֶם.", "אָמְרוּ", "לוֹ", "אִישִׁי", "כֹהֵן", "גָּדוֹל", "אָנוּ", "שְׁלוּחֵי", "בֵית", "דִּין", "וְאַתָּה", "שְׁלוּחֵנוּ", "וּשְׁלִיחַ", "בֵּית", "דִּין", "מַשְׁבִּיעִין", "אָנוּ", "עָלֶיךָ", "בְּמִי", "שֶׁשִּׁכֵּן", "שְׁמוֹ", "בַבַּיִת", "הַזֶּה", "שֶׁלֹּא", "תְשַׁנֶּה", "דָבָר", "מִכָּל", "מַה", "שֶּׁאָמַרְנוּ", "לָךְ.", "הוּא", "פוֹרֵשׁ", "וּבוֹכֶה", "וְהֵן", "פּוֹרְשִׁין", "וּבוֹכִין:"]
def paragraph2 : List String := ["הלכה:", "עַל", "גַּבֵּי", "שַׁעַר", "הַמַּיִם", "הָיְיתָה", "וְסָמוּךְ", "לְלִישְׁכָּתוֹ", "הָיְתָה."]
def paragraph3 : List String := ["הוּא", "פוֹרֵשׁ", "וּבוֹכֶה.", "שֶׁנֶּחְשָׁד.", "וְהֵן", "פּוֹרְשִׁין", "וּבוֹכִין.", "שֶׁצָּרְכוּ", "לְכָךְ.", "וְלָמָּה", "מַשְׁבִּיעִין", "אוֹתוֹ.", "מִפְּנֵי", "הַבֳּיֵיתּוֹסִין.", "שֶׁהָיוּ", "אוֹמְרִין.", "יַקְטִיר", "מִבַּחוּץ", "וְיַכְנִיס", "מִבִפְנִים."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Party where | priest | elders deriving DecidableEq
open Party
inductive Reason where | suspected | hadToSuspect deriving DecidableEq
open Reason
abbrev cause : Party → Reason | priest => suspected | elders => hadToSuspect
abbrev weeps (p : Party) := p = priest ∨ p = elders

theorem textualCase (p : Party) :
    ((words.drop 44).take 6 = ["הוּא", "פוֹרֵשׁ", "וּבוֹכֶה", "וְהֵן", "פּוֹרְשִׁין", "וּבוֹכִין:"]) ∧
    (weeps p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 59).take 4 = ["הוּא", "פוֹרֵשׁ", "וּבוֹכֶה.", "שֶׁנֶּחְשָׁד."] ∧
     (words.drop 63).take 5 = ["וְהֵן", "פּוֹרְשִׁין", "וּבוֹכִין.", "שֶׁצָּרְכוּ", "לְכָךְ."]) ∧
    ((weeps priest ∧ weeps elders) ∧ cause priest ≠ cause elders) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothSidesWeepAfterTheOath
