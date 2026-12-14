import VerifiedTalmud.Catalog
/-! 2:3:2–3. The flags select the rabbis’ view (the Mishnah follows Rebbi) and the intermediate days of a holiday. The flags record that the work gives shade the plant grows by and that it only guards the plant, as dirtying does. -/
namespace Talmud.DirtyingSaplingsAndShade
open Catalog

def paragraph2 : List String := ["הלכה:", "מְזָהֲמִין", "אֶת", "הַנְּטִיעוֹת", "כו׳.", "מַתְנִיתָא", "דְּרִבִּי", "בְּרָם", "כְרַבָּנִין", "מְזָהֲמִין", "מְתַלְּעִין", "בַּשְּׁבִיעִית", "אֲבָל", "לֹא", "בַּמּוֹעֵד.", "כָּאן", "וְכָאן", "אֵין", "מְגַזְּמִין", "אֲבָל", "נוֹטֵל", "הוּא", "אֶת", "הָרוֹאֶה."]
def paragraph3 : List String := ["רִבִּי", "יוֹסָה", "אָמַר", "רִבִּי", "אָבוּנָה", "בָּעֵי", "מַה", "בֵּין", "הַמְּזָהֵם", "לָעוֹשֶׂה", "לָהּ", "בַּיִת.", "הַמְּזָהֵם", "אֵינוֹ", "אֶלָּא", "כְמוֹשִׁיב", "שׁוֹמֵר", "בַּיִת", "עוֹשֶׂה", "לָהּ", "צֵל", "וְהִיא", "גְדֵילָה", "מַחֲמָתָן."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayTend (rabbis holiday : Bool) := rabbis && !holiday
abbrev forbidden (makesShade watchmanOnly : Bool) := makesShade && !watchmanOnly

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 3 = ["מַתְנִיתָא", "דְּרִבִּי", "בְּרָם"]) else
  false

theorem textualCase (r h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 6 = ["מְזָהֲמִין", "מְתַלְּעִין", "בַּשְּׁבִיעִית", "אֲבָל", "לֹא", "בַּמּוֹעֵד."]) ∧
    (mayTend r h = true ↔ r = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

theorem consequence (s w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 36).take 5 = ["הַמְּזָהֵם", "אֵינוֹ", "אֶלָּא", "כְמוֹשִׁיב", "שׁוֹמֵר"]) ∧
    (forbidden s w = true ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.DirtyingSaplingsAndShade
