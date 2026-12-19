import VerifiedTalmud.Catalog
/-! 3:2:3. Compare the eulogy teaching with the incident involving the teachers. Both pause for Shema. Preserve the additional pause for prayer as a report. Use the passage’s allocation of the Mishnah to the first day and the other teaching to the second. Track the opportunity to begin Shema before reaching the line. -/
namespace Talmud.InterruptingTheEulogyOnTwoDays
open Catalog

def words : List String := ["תַּנִּי", "[הַמְּהַסְפֵּד]", "וְכָל", "הָעוֹסְקִין", "בָּהֶסְפֵּד", "מַפְסִיקִין", "לְקִרְיַת", "שְׁמַע", "וְאֵין", "מַפְסִיקִין", "לִתְפִילָּה.", "מַעְשֵׂה", "הָיָה", "וְהִפְסִיקוּ", "רִבּוֹתֵינוּ", "לְקִרְיַת", "שְׁמַע", "וְלִתְפִילָּה.", "וְהָא", "תַנִּינָן", "אִם", "יְכוֹלִין", "לְהַתְחִיל", "וְלִגְמוֹר.", "מַתְנִיתָא", "בְּיוֹם", "הָרִאשׁוֹן.", "וּמַה", "דְתַנִּי", "תַּנָּא", "בְּיוֹם", "הַשֵּׁנִי."]

def pauses (prayer precedent : Bool) := !prayer || precedent
def shema (first timeEnough : Bool) := !first || timeEnough

theorem textualCase (prayer : Bool) :
    ((words.drop 5).take 6 = ["מַפְסִיקִין", "לְקִרְיַת", "שְׁמַע", "וְאֵין", "מַפְסִיקִין", "לִתְפִילָּה."] ∧
     (words.drop 11).take 7 = ["מַעְשֵׂה", "הָיָה", "וְהִפְסִיקוּ", "רִבּוֹתֵינוּ", "לְקִרְיַת", "שְׁמַע", "וְלִתְפִילָּה."]) ∧
    (pauses prayer true ≠ pauses prayer false ↔ prayer = true) := by
  refine ⟨by decide, ?_⟩
  cases prayer <;> decide

theorem consequence (time : Bool) :
    ((words.drop 20).take 4 = ["אִם", "יְכוֹלִין", "לְהַתְחִיל", "וְלִגְמוֹר."] ∧
     (words.drop 24).take 3 = ["מַתְנִיתָא", "בְּיוֹם", "הָרִאשׁוֹן."] ∧
     (words.drop 27).take 5 = ["וּמַה", "דְתַנִּי", "תַּנָּא", "בְּיוֹם", "הַשֵּׁנִי."]) ∧
    (shema true time ≠ shema false time ↔ time = false) := by
  refine ⟨by decide, ?_⟩
  cases time <;> decide

end Talmud.InterruptingTheEulogyOnTwoDays
