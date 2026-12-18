import VerifiedTalmud.Catalog
/-! 3:3:1–2. The flag says whether it is a woman. Your sons, not your daughters. -/
namespace Talmud.ToYourSonsNotDaughters
open Catalog

def paragraph1 : List String := ["משנה:", "נָשִׁים", "וַעֲבָדִים", "וּקְטַנִּים", "פְּטוּרִין", "מִקִּרְיַת", "שְׁמַע", "וּמִן", "הַתְּפִילִּין", "וְחַיָיבִין", "בִּתְפִילָּה", "וּבִמְזוּזָה", "וּבְבִרְכַּת", "הַמָּזוֹן."]
def paragraph2 : List String := ["הלכה:", "נָשִׁים", "מְנַיִין", "וְלִמַּדְתֶּם", "אוֹתָם", "אֶת", "בְּנֵיכֶם.", "אֶת", "בְּנֵיכֶם", "וְלֹא", "אֶת", "בְּנוֹתֵיכֶם."]

def words : List String := paragraph1 ++ paragraph2
abbrev shema3194 (woman : Bool) : Bool := !woman

theorem textualCase  :
    ((words.drop 1).take 8 = ["נָשִׁים", "וַעֲבָדִים", "וּקְטַנִּים", "פְּטוּרִין", "מִקִּרְיַת", "שְׁמַע", "וּמִן", "הַתְּפִילִּין"]) ∧
    (shema3194 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["אֶת", "בְּנֵיכֶם", "וְלֹא", "אֶת", "בְּנוֹתֵיכֶם."]) ∧
    (shema3194 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToYourSonsNotDaughters
