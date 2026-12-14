import VerifiedTalmud.Catalog
/-! 10:14:6. The first flag marks the first wrench, the second that a wrench was made. Every wrench is made by a wrench except the first, which was created. The first flag marks one source, the second that further rules were learned from it. From one Sabbath prohibition many were learned. Rebbi Ḥanina and Rebbi Mana are not named: the catalog’s Rabbi Mana (I) and (II) cannot be told apart here, and plain Rebbi Ḥanina of this generation is not the catalog’s Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.FromOneWrenchManyWrenches
open Catalog

def words : List String := ["הוּא", "הָיָה", "אוֹמֵר.", "צְבַת", "בִּצְבַת", "עֲבַד.", "צְבָתָא", "קַדְמִיָיתָא", "מָה", "הַוָות.", "בִּירְיָיה", "הַוָות.", "אָמַר", "רִבִּי", "חֲנִינָה", "קוֹמֵי", "רִבִּי", "מָנָא.", "וּמַה", "אַתְּ", "אֲמַר", "לָהּ.", "מִצְּבָתָא", "אַחַת", "לָמְדוּ", "כַמָּה", "צְבִיתוֹת.", "וָכָא", "מִשְּׁבִיתָה", "אַחַת", "לָמְדוּ", "כַמָּה", "שְׁבִיתוֹת."]

abbrev madeByWrench (isFirst made : Bool) := made && !isFirst
abbrev derivedMany (oneSource learned : Bool) := oneSource && learned

theorem textualCase (m : Bool) :
    ((words.drop 6).take 6 = ["צְבָתָא", "קַדְמִיָיתָא", "מָה", "הַוָות.", "בִּירְיָיה", "הַוָות."]) ∧
    (madeByWrench true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    ((words.drop 27).take 6 = ["וָכָא", "מִשְּׁבִיתָה", "אַחַת", "לָמְדוּ", "כַמָּה", "שְׁבִיתוֹת."]) ∧
    (derivedMany true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FromOneWrenchManyWrenches
