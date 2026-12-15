import VerifiedTalmud.Catalog
/-! 66a:8–9. The first flag marks that they saw a human form, the second that it was truly seen. Rav Yehuda (א״ר יהודה; the English reads Rav Yehuda) requires the human form. Demons have a shadow but no shadow of a shadow; the second flag marks a shadow of a shadow, which proves a person. Rabbi Ḥanina is taken as rabbi-chanina-b-chama. -/
namespace Talmud.ShadowOfAShadow
open Catalog

def paragraph8 : List String := ["גמ׳", "וליחוש", "שמא", "שד", "הוא", "א\"ר", "יהודה", "כשראו", "לו", "דמות", "אדם"]
def paragraph9 : List String := ["אינהו", "נמי", "אידמויי", "אידמו", "דחזו", "ליה", "בבואה", "אינהו", "נמי", "אית", "להו", "בבואה", "דחזו", "ליה", "בבואה", "דבבואה", "ודלמא", "אינהו", "נמי", "אית", "להו", "א\"ר", "חנינא", "לימדני", "יונתן", "בני", "בבואה", "אית", "להו", "בבואה", "דבבואה", "לית", "להו"]

def words : List String := paragraph8 ++ paragraph9
abbrev trustVoice (humanForm seenTrue : Bool) : Bool := humanForm && seenTrue
abbrev provenHuman (shadow shadowOfShadow : Bool) : Bool := shadow && shadowOfShadow

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 1 = ["יהודה"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 33).take 1 = ["חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 7).take 4 = ["כשראו", "לו", "דמות", "אדם"]) ∧
    (trustVoice true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 37).take 7 = ["בבואה", "אית", "להו", "בבואה", "דבבואה", "לית", "להו"]) ∧
    (provenHuman true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ShadowOfAShadow
