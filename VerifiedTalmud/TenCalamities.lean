import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:1. Five are assigned to the seventeenth of Tammuz and five to the ninth of Av. The two destructions of the Temple are two of the five. -/
namespace Talmud.TenCalamities
open Catalog

def words : List String := ["משנה:", "חֲמִשָּׁה", "דְבָרִים", "אֵירְעוּ", "אֶת", "אֲבוֹתֵינוּ", "בְּשִׁבְעָה", "עָשָׂר", "בְּתַמּוּז", "וַחֲמִשָּׁה", "בְּתִשְׁעָה", "בְאָב.", "בְּשִׁבְעָה", "עָשָׂר", "בְּתַמּוּז", "נִשְׁתַּבְּרוּ", "הַלּוּחוֹת", "וּבָטַל", "הַתָּמִיד", "וְהוֹבְקְעָה", "הָעִיר", "וְשָׂרַף", "אַפּוֹסְטוֹמוֹס", "אֶת", "הַתּוֹרָה", "וְהֶעֱמִיד", "צֶלֶם", "בַּהֵיכָל.", "בְּתִשְׁעָה", "בְאָב", "נִגְזַר", "עַל", "אֲבוֹתֵינוּ", "שֶׁלֹּא", "יִכָּנְסוּ", "לָאָרֶץ", "וְחָרַב", "הַבַּיִת", "בָּרִאשׁוֹנָה", "וּבַשְּׁנִיָּה", "וְנִלְכְּדָה", "בֶּיתָּר", "וְנֶחְרְשָׁה", "הָעִיר."]


def participant (p : Person) : Bool :=
  if p = «apostomos» then decide ((words.drop 22).take 1 = ["אַפּוֹסְטוֹמוֹס"]) else
  false

theorem textualCase (t a : Nat) :
    (participant «apostomos» = true) ∧
    (((words.drop 1).take 11 = ["חֲמִשָּׁה", "דְבָרִים", "אֵירְעוּ", "אֶת", "אֲבוֹתֵינוּ", "בְּשִׁבְעָה", "עָשָׂר", "בְּתַמּוּז", "וַחֲמִשָּׁה", "בְּתִשְׁעָה", "בְאָב."]) ∧
    (t = 5 → a = 5 → t + a = 10)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a d : Nat) :
    (participant «apostomos» = true) ∧
    (((words.drop 36).take 4 = ["וְחָרַב", "הַבַּיִת", "בָּרִאשׁוֹנָה", "וּבַשְּׁנִיָּה"]) ∧
    (a = 5 → d = 2 → a - d = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenCalamities
