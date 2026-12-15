import VerifiedTalmud.Catalog
/-! 1:1:6. For the private-domain cases in the teaching, model the monetary loss and the full payment in the same units. Apply the same full-payment condition in the two clauses. The conclusion is restricted to the stated cases. -/
namespace Talmud.FullPaymentForDerivativesOfFoot
open Catalog

def words : List String := ["תּוֹלְדוֹת", "הָרֶגֶל.", "תַּנֵּי.", "בְּהֵמָה", "שֶׁנִּכְנְסָה", "לִרְשׁוּת", "הַיָּחִיד", "וְהִזִּיקָה", "בֵּין", "בְּיָדָהּ", "בֵּין", "בְּרַגְלָהּ", "בֵּין", "בְְּקַרְנָהּ", "בֵּין", "בְּעוֹל", "שֶׁעָלֶיהָ", "בֵּין", "בְּשָׁלִיף", "שֶׁיֵּשׁ", "בָּהּ", "בֵּין", "בָּעֲגָלָה", "שֶׁהִיא", "מוֹשֶׁכֶת.", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם.", "וְהַמַּזִּיק", "בַּכַּרְמְלִית", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם."]

abbrev payment70 (damage paid : Nat) := paid = damage

theorem textualCase (d p : Nat) :
    ((words.drop 8).take 6 = ["בֵּין", "בְּיָדָהּ", "בֵּין", "בְּרַגְלָהּ", "בֵּין", "בְְּקַרְנָהּ"] ∧
     (words.drop 14).take 14 = ["בֵּין", "בְּעוֹל", "שֶׁעָלֶיהָ", "בֵּין", "בְּשָׁלִיף", "שֶׁיֵּשׁ", "בָּהּ", "בֵּין", "בָּעֲגָלָה", "שֶׁהִיא", "מוֹשֶׁכֶת.", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם."]) ∧
    (payment70 d p → d - p = 0 ∧ p - d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold payment70
  omega

theorem consequence (d p q : Nat) :
    ((words.drop 25).take 3 = ["מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם."] ∧
     (words.drop 28).take 5 = ["וְהַמַּזִּיק", "בַּכַּרְמְלִית", "מְשַׁלֵּם", "נֶזֶק", "שָׁלֵם."]) ∧
    (payment70 d p → payment70 d q → p = q) := by
  refine ⟨by decide, ?_⟩
  unfold payment70
  omega

end Talmud.FullPaymentForDerivativesOfFoot
