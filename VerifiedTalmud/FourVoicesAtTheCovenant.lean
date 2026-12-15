import VerifiedTalmud.Catalog
/-! 9:3:5. Distinguish the role of the father from the person performing the act. Roles may be held by the same individual. Use the bystanders’ wish for the future and the reciter’s concluding blessing as separate themes. -/
namespace Talmud.FourVoicesAtTheCovenant
open Catalog

def words : List String := ["הַמָּל", "צָרִיךְ", "לוֹמַר", "בָּרוּךְ", "אֲשֶׁר", "קִידְּשָׁנוּ", "בְמִצְוֹתָיו", "וְצִיוָּנוּ", "עַל", "הַמִּילָה.", "אֲבִי", "הַבֶּן", "אוֹמֵר", "בָּרוּךְ", "אֲשֶׁר", "קִידְּשָׁנוּ", "בְמִצְוֹתָיו", "וְצִיוָּנוּ", "לְהַכְנִיסוֹ", "בִּבְרִיתוֹ", "שֶׁל", "אַבְרָהָם", "אָבִינוּ.", "הָעוֹמְדִים", "שָׁם", "צְרִיכִין", "לוֹמַר", "כְּשֵׁם", "שֶׁהִכְנַסְתּוֹ", "לַבְּרִית", "כֵּן", "תַּכְנִיסֵהוּ", "לְתוֹרָה", "וּלְחוּפָּה.", "הַמְבָרֵךְ", "צָרִיךְ", "לוֹמַר", "בָּרוּךְ", "אֲשֶׁר", "קִידֵּשׁ", "יְדִיד", "מִבֶּטֶן", "וְחוֹק", "בִּשְׁאֵירוֹ", "שָׂם", "וְצֵאֶצָאָיו", "חָתַם", "בְּאוֹת", "בְּרִית", "קוֹדֶשׁ", "עַל", "כֵּן", "בִּשְׂכַר", "זֹאת", "אֵל", "חַי", "חֶלְקֵינוּ", "צוּרֵינוּ", "צַוֶּה", "לְהַצִּיל", "יְדִידוּת", "שְׁאֵירֵינוּ", "מִשַּׁחַת.", "בָּרוּךְ", "אַתָּה", "יי", "כּוֹרֵת", "הַבְּרִית."]

inductive Speaker where | officiant | father | witnesses | reciter deriving DecidableEq
inductive Theme where | act | entry | future | conclusion deriving DecidableEq
abbrev assigned : Speaker → Theme | .officiant => .act | .father => .entry | .witnesses => .future | .reciter => .conclusion

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 21).take 2 = ["אַבְרָהָם", "אָבִינוּ."]) else
  false

theorem textualCase (s : Speaker) :
    (inPassage «abraham» = true ∧
     (words.drop 0).take 3 = ["הַמָּל", "צָרִיךְ", "לוֹמַר"] ∧
     (words.drop 10).take 3 = ["אֲבִי", "הַבֶּן", "אוֹמֵר"] ∧
     (words.drop 18).take 5 = ["לְהַכְנִיסוֹ", "בִּבְרִיתוֹ", "שֶׁל", "אַבְרָהָם", "אָבִינוּ."]) ∧
    (assigned s = .entry ↔ s = .father) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x y : Speaker) :
    (inPassage «abraham» = true ∧
     (words.drop 23).take 4 = ["הָעוֹמְדִים", "שָׁם", "צְרִיכִין", "לוֹמַר"] ∧
     (words.drop 32).take 2 = ["לְתוֹרָה", "וּלְחוּפָּה."] ∧
     (words.drop 34).take 3 = ["הַמְבָרֵךְ", "צָרִיךְ", "לוֹמַר"] ∧
     (words.drop 66).take 2 = ["כּוֹרֵת", "הַבְּרִית."]) ∧
    (assigned x = assigned y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.FourVoicesAtTheCovenant
