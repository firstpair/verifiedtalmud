import VerifiedTalmud.Catalog
/-! 10a:8–9. For the Rabbis assume pit damages exclude utensils. The earlier omission becomes possible if the list is selective, as illustrated by the concealed-property case. Rabbi Yehuda includes utensils in pit liability. Reading the unexpected object of fire damage as scorched soil or stones instead of utensils removes the conflict independently of omissions. -/
namespace Talmud.UnusualFireDamageAndTheOmittedRule
open Catalog

def paragraph8 : List String := ["אלא", "לעולם", "רבנן", "היא", "ותנא", "ושייר", "מאי", "שייר", "דהאי", "שייר", "שייר", "טמון"]
def paragraph9 : List String := ["איבעית", "אימא", "לעולם", "ר'", "יהודה", "ודבר", "שאין", "ראוי", "לה", "לאו", "לאתויי", "כלים", "אלא", "לאתויי", "ליחכה", "נירו", "וסכסכה", "אבניו"]

def words : List String := paragraph8 ++ paragraph9
def context10ap9 : List String := ["איבעית", "אימא", "לעולם", "ר'", "יהודה", "ודבר", "שאין", "ראוי", "לה", "לאו", "לאתויי", "כלים", "אלא", "לאתויי", "ליחכה", "נירו", "וסכסכה", "אבניו"]
def context10ap6 : List String := ["הא", "מני", "ר'", "יהודה", "היא", "דמחייב", "על", "נזקי", "כלים", "בבור"]
def context10ap7 : List String := ["אי", "רבי", "יהודה", "אימא", "סיפא", "חומר", "באש", "מבבור", "שהאש", "דרכה", "לילך", "ולהזיק", "ומועד", "לאכול", "בין", "דבר", "הראוי", "לה", "ובין", "דבר", "שאינו", "ראוי", "לה", "מה", "שאין", "כן", "בבור", "דבר", "הראוי", "לה", "מאי", "נינהו", "עצים", "דבר", "שאין", "ראוי", "לה", "מאי", "נינהו", "כלים", "מה", "שאין", "כן", "בבור", "אי", "ר'", "יהודה", "הא", "אמרת", "מחייב", "היה", "ר'", "יהודה", "על", "נזקי", "כלים", "בבור"]
def fits (pitVessels readsVessels omissions : Bool) :=
  (pitVessels || omissions) && !(pitVessels && readsVessels)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context10ap9.drop 3).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (vessels selective : Bool) :
    ((words.drop 0).take 6 = ["אלא", "לעולם", "רבנן", "היא", "ותנא", "ושייר"] ∧
     (words.drop 10).take 2 = ["שייר", "טמון"]) ∧
    (((context10ap7.drop 33).take 7 = ["דבר", "שאין", "ראוי", "לה", "מאי", "נינהו", "כלים"]) ∧ (fits false vessels selective = true ↔ selective = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases vessels <;> cases selective <;> decide

theorem consequence (vessels selective : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 16 = ["לעולם", "ר'", "יהודה", "ודבר", "שאין", "ראוי", "לה", "לאו", "לאתויי", "כלים", "אלא", "לאתויי", "ליחכה", "נירו", "וסכסכה", "אבניו"]) ∧
    (((context10ap6.drop 5).take 5 = ["דמחייב", "על", "נזקי", "כלים", "בבור"] ∧ (context10ap7.drop 33).take 7 = ["דבר", "שאין", "ראוי", "לה", "מאי", "נינהו", "כלים"]) ∧ (fits true vessels selective = true ↔ vessels = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases vessels <;> cases selective <;> decide

end Talmud.UnusualFireDamageAndTheOmittedRule
