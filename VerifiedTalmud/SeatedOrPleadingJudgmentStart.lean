import VerifiedTalmud.Catalog
/-! 1:2:9. Two Babylonian Amoraim, Rav Jeremiah and Rav Joseph, disagree; which said what is not stated, and both are left unnamed (no catalog entry is certain for them in the Jerusalem Talmud). Flags: the judges are seated; the litigants have begun to present their claims. On the first view seating suffices. On the second view the case begins only once the claims are heard; the views differ when the judges are seated but no claim has yet been presented. -/
namespace Talmud.SeatedOrPleadingJudgmentStart
open Catalog

def words : List String := ["וְלֹא", "לָדִין.", "רַב", "יִרְמְיָה", "וְרַב", "יוֹסֵף.", "חַד", "אָמַר.", "מִשֶּׁיָּשְׁבוּ", "בַּדִּין.", "וְחוּרָנָה", "אָמַר.", "מִשֶּׁיַּשְׁמִיעוּ", "טַעֲנוֹתֵיהֶן."]

abbrev begunFirst (seated pleaded : Bool) : Bool := seated
abbrev begunSecond (seated pleaded : Bool) : Bool := seated && pleaded

theorem textualCase (p : Bool) :
    ((words.drop 6).take 4 = ["חַד", "אָמַר.", "מִשֶּׁיָּשְׁבוּ", "בַּדִּין."]) ∧
    (begunFirst true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 10).take 4 = ["וְחוּרָנָה", "אָמַר.", "מִשֶּׁיַּשְׁמִיעוּ", "טַעֲנוֹתֵיהֶן."]) ∧
    (begunFirst true false = true ∧ begunSecond true false = false ∧ begunSecond true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeatedOrPleadingJudgmentStart
