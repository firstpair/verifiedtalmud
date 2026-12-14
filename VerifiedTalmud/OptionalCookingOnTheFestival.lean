import VerifiedTalmud.Catalog
/-! 6:2:2. The mishna cited lists four: one who desecrates sancta, abases the holidays, breaks Abraham’s covenant, or is insolent against the Torah, even with learning and good deeds. Rebbi Jeremiah: if he wants he cooks, if not he does not. The flags mark an optional matter and his wish; only an optional matter left unwanted goes undone. -/
namespace Talmud.OptionalCookingOnTheFestival
open Catalog

def words : List String := ["הלכה:", "מַה", "שְׁבוּת.", "לֹא", "כֵן", "תַּנִּינָן.", "הַמְחַלֵּל", "אֶת", "הַקֳּדָשִׁים.", "וְהַמְבַזֶּה", "אֶת", "הַמּוֹעֲדוֹת.", "וְהַמֵּיפֵר", "בְּרִיתוֹ", "שֶׁלְאַבְרָהָם", "אָבִינוּ.", "וְהַמְגַלֶּה", "פָנִים", "בַּתּוֹרָה.", "אַף", "עַל", "פִּי", "שֶׁיֵּשׁ", "בְּיָדוֹ", "תּוֹרָה", "וּמַעֲשִׂים", "טוֹבִים", "אֵין", "לוֹ", "חֵלֶק", "לָעוֹלָם", "הַבָּא.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "מָהוּ", "רְשׁוּת.", "רָצָה", "בִישֵּׁל", "רָצָה", "לֹא", "בִישֵּׁל."]

abbrev offenders : List String := ["desecrates sancta", "abases the holidays", "breaks the covenant", "insolent against the Torah"]
abbrev cooks (optional wants : Bool) := !optional || wants

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 32).take 3 = ["אָמַר", "רִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 27).take 4 = ["אֵין", "לוֹ", "חֵלֶק", "לָעוֹלָם"]) ∧
    (offenders.length = 4 ∧ "abases the holidays" ∈ offenders) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 37).take 4 = ["רָצָה", "בִישֵּׁל", "רָצָה", "לֹא"]) ∧
    (cooks o w = false ↔ o = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

end Talmud.OptionalCookingOnTheFestival
