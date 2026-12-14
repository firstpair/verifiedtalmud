import VerifiedTalmud.Catalog
/-! 6:3:1. A mina is one hundred denars; he adds one half to cash. He writes one fifth less than the appraisal. -/
namespace Talmud.DowryCommitmentsAndTheFifth
open Catalog

def words : List String := ["משנה:", "פָּסְקָה", "לְהַכְנִיס", "לוֹ", "אֶלֶף", "דֵּינָר", "הוּא", "פּוֹסֵק", "כְּנֶגְדּוֹ", "בַחֲמִשָּׁה", "עָשָׂר", "מְנָה.", "כְּנֶגֶד", "הַשּׁוּם", "הוּא", "פוֹסֵק", "פָּחוֹת", "חוֹמֶשׁ.", "שׁוּם", "בִּמְנָה", "וְשָׁוֶה", "מְנָה", "אֵין", "לוֹ", "אֶלָּא", "מְנָה.", "שׁוּם", "מְנָה", "הִיא", "נוֹתֶנֶת", "שְׁלֹשִׁים", "וְאֶחָד", "דֵּינָר.", "בְּאַרְבַּע", "מֵאוֹת", "הִיא", "נוֹתֶנֶת", "חֲמֵשׁ", "מֵאוֹת", "וּמַה", "שֶׁהֶחָתָן", "פּוֹסֵק", "הוּא", "פוֹסֵק", "פָּחוֹת", "חוֹמֶשׁ."]

theorem textualCase (cash mina : Nat) :
    ((words.drop 4).take 8 = ["אֶלֶף", "דֵּינָר", "הוּא", "פּוֹסֵק", "כְּנֶגְדּוֹ", "בַחֲמִשָּׁה", "עָשָׂר", "מְנָה."]) ∧
    (cash = 1000 → mina = 100 → cash + cash / 2 = 15 * mina) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (value : Nat) :
    ((words.drop 33).take 6 = ["בְּאַרְבַּע", "מֵאוֹת", "הִיא", "נוֹתֶנֶת", "חֲמֵשׁ", "מֵאוֹת"]) ∧
    (value = 500 → value - value / 5 = 400) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DowryCommitmentsAndTheFifth
